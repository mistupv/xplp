/*  app.js -- Web interface for the SLPDNF prototype.

    SWI-Prolog runs in the browser (WebAssembly). The Prolog sources of the
    prototype are fetched from SRC_DIR and loaded into the engine; the
    page then only calls api_load/2 and api_explain/2 (see src/api.pl),
    which return JSON.
*/

"use strict";

// Location of the Prolog sources and of the examples, relative to this page.
const SRC_DIR = "../src/";
const EXAMPLES_DIR = "../examples/";
const MODULES = ["lpad.pl", "choice.pl", "nlg.pl", "slpdnf.pl", "api.pl"];

const EXAMPLES = [
  { name: "COVID-19, with annotations", file: "covid_ann.pl",
    queries: ["covid(p1)", "protected(p1)", "person(p1), \\+ vulnerable(p1)", "covid(X)"] },
  { name: "Burglary alarm (ProbLog syntax)", file: "alarm.pl",
    queries: ["calls(john)", "alarm", "\\+ calls(mary)"] },
  { name: "Friends and smokers (ProbLog syntax)", file: "smokers.pl",
    queries: ["smokes(angelika)", "\\+ smokes(angelika)", "smokes(joris)", "asthma(angelika)"] },
  { name: "Loan applications", file: "loan.pl",
    queries: ["approved(ann)", "approved(bob)", "\\+ approved(bob)"] },
  { name: "Power grid", file: "power_grid.pl",
    queries: ["outage(h1)", "outage(h2)", "powered(h1)"] },
  { name: "COVID-19 (running example)", file: "covid.pl",
    queries: ["covid(p1)", "protected(p1)"] },
  { name: "COVID-19 without negation (Example 3.1)", file: "covid_pos.pl",
    queries: ["covid(p1)", "covid(X)"] },
  { name: "Two rules for the same atom", file: "two_rules.pl",
    queries: ["q", "a"] },
  { name: "Colors, with annotations", file: "colors_ann.pl",
    queries: ["mild(b1)", "strong(b1)"] },
];

let swipl = null;          // the Prolog engine
let loadedText = null;     // the program text that is currently loaded
let loadedLines = [];      // the lines where the clauses c1, c2, ... start

const $ = (id) => document.getElementById(id);

function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
}

function setStatus(text, kind) {
  const s = $("status");
  s.textContent = text;
  s.className = "status" + (kind ? " " + kind : "");
}

function message(container, kind, text) {
  container.append(el("div", "msg " + kind, text));
}

// Prolog strings come back as objects in some versions of swipl-wasm.
function str(x) {
  if (typeof x === "string") return x;
  if (x && typeof x === "object" && "v" in x) return x.v;
  return String(x);
}

function callApi(pred, text) {
  const q = swipl.prolog.query(`api:${pred}(Text, JSON)`, { Text: text });
  try {
    const r = q.once();
    if (!r || !r.JSON) throw new Error(`${pred} failed`);
    return JSON.parse(str(r.JSON));
  } finally {
    if (q.close) q.close();
  }
}

// Let the browser repaint before a (synchronous) Prolog computation.
const nextFrame = () => new Promise((resolve) => setTimeout(resolve, 20));

function setBusy(busy) {
  $("load").disabled = busy;
  // Explain needs a loaded program.
  $("explain").disabled = busy || loadedText === null;
}

// Briefly highlight an element, so that the user sees that it was updated.
function flash(e) {
  e.classList.remove("flash");
  void e.offsetWidth;            // restart the animation
  e.classList.add("flash");
}

const now = () => new Date().toLocaleTimeString();

/* Initialization */

async function init() {
  const sel = $("examples");
  EXAMPLES.forEach((ex, i) => {
    const o = el("option", null, ex.name);
    o.value = i;
    sel.append(o);
  });
  sel.addEventListener("change", () => selectExample(+sel.value));
  $("program").addEventListener("input", updateLoadState);
  $("program").addEventListener("scroll", scrollLabels);
  new ResizeObserver(showLabels).observe($("program"));
  $("load").addEventListener("click", () => loadProgram());
  $("query-form").addEventListener("submit", (e) => {
    e.preventDefault();
    explainQuery();
  });

  try {
    swipl = await SWIPL({
      arguments: ["-q"],
      locateFile: (path) => `swipl/${path}`,
    });
    swipl.FS.mkdir("/slpdnf");
    for (const m of MODULES) {
      const resp = await fetch(SRC_DIR + m, { cache: "no-cache" });
      if (!resp.ok) throw new Error(`cannot fetch ${SRC_DIR + m} (${resp.status})`);
      swipl.FS.writeFile("/slpdnf/" + m, await resp.text());
    }
    const ok = swipl.prolog.query("use_module('/slpdnf/api')").once();
    if (!ok || ok.success === false) throw new Error("cannot load api.pl");
  } catch (err) {
    setStatus("Error", "error");
    message($("program-messages"), "error",
      "The Prolog engine could not be started: " + err.message +
      "\n(The page must be served over HTTP, e.g., python3 -m http.server.)");
    return;
  }
  setStatus("Ready");
  await selectExample(0);
  setBusy(false);
}

// Selecting an example only shows its code (it is loaded with "Load
// program") and its suggested queries.
async function selectExample(i) {
  const ex = EXAMPLES[i];
  try {
    const resp = await fetch(EXAMPLES_DIR + ex.file, { cache: "no-cache" });
    if (!resp.ok) throw new Error(resp.status);
    $("program").value = await resp.text();
    $("program").scrollTop = 0;
  } catch (err) {
    message($("program-messages"), "error", `Cannot fetch ${ex.file}`);
    return;
  }
  $("program-messages").replaceChildren();
  showSuggestions(ex.queries);
  $("query").value = ex.queries[0] || "";
  clearResults();
  updateLoadState();
}

function showSuggestions(queries) {
  const box = $("suggestions");
  box.replaceChildren();
  queries.forEach((q) => {
    const b = el("button", "chip", q);
    b.type = "button";
    // Selecting a suggested query only puts it in the query box.
    b.addEventListener("click", () => {
      $("query").value = q;
      $("query").focus();
    });
    box.append(b);
  });
}

function updateLoadState() {
  const state = $("load-state");
  if (loadedText === null) {
    state.textContent = "Not loaded yet.";
  } else if ($("program").value !== loadedText) {
    state.textContent = "Not loaded: the explanations refer to the last loaded program.";
  } else {
    state.textContent = "Loaded.";
  }
  showLabels();
}

/* The labels (c1), (c2), ... of the clauses are shown at the left of the
   program, next to the line where each clause starts, as long as the text of
   the editor is the loaded program. Since long lines are wrapped, the
   position of each line is computed using a hidden copy of the text with the
   same layout. */

function showLabels() {
  const ta = $("program");
  const box = $("labels");
  const labels = new Map();                  // line -> labels of its clauses
  if (loadedText !== null && ta.value === loadedText) {
    loadedLines.forEach((line, i) => {
      labels.set(line, (labels.get(line) || []).concat(`c${i + 1}`));
    });
  }
  const spans = [...labels].map(([line, cs]) => {
    const s = el("span", null, `(${cs.join(",")})`);
    s.dataset.line = line;
    return s;
  });
  box.replaceChildren(...spans);
  // The column only gets wider if some label does not fit.
  $("editor").style.removeProperty("--gutter");
  const width = Math.max(0, ...spans.map((s) => s.offsetWidth)) + 12;
  if (width > $("gutter").offsetWidth) $("editor").style.setProperty("--gutter", `${width}px`);
  if (spans.length === 0) return;

  const copy = el("div");
  const style = getComputedStyle(ta);
  ["fontFamily", "fontSize", "fontWeight", "lineHeight", "letterSpacing", "tabSize",
    "paddingTop", "paddingRight", "paddingLeft"].forEach((p) => { copy.style[p] = style[p]; });
  Object.assign(copy.style, {
    position: "absolute", visibility: "hidden", top: "0", left: "0",
    width: `${ta.clientWidth}px`, boxSizing: "border-box",
    whiteSpace: "pre-wrap", overflowWrap: "break-word",
  });
  loadedText.split("\n").forEach((line) => copy.append(el("div", null, line || "\u200b")));
  document.body.append(copy);
  spans.forEach((s) => { s.style.top = `${copy.children[s.dataset.line - 1].offsetTop}px`; });
  copy.remove();
  scrollLabels();
}

// After loading a program, scroll to its first clause if no label is visible
// (e.g., because of the annotations at the beginning of the program).
function revealLabels() {
  const ta = $("program");
  const tops = [...$("labels").children].map((s) => parseFloat(s.style.top));
  const visible = (y) => y >= ta.scrollTop && y < ta.scrollTop + ta.clientHeight - 20;
  if (tops.length > 0 && !tops.some(visible)) ta.scrollTop = Math.min(...tops) - 30;
}

function scrollLabels() {
  $("labels").style.transform = `translateY(${-$("program").scrollTop}px)`;
}

/* Loading a program */

async function loadProgram() {
  const msgs = $("program-messages");
  msgs.replaceChildren();
  setStatus("Loading program\u2026", "busy");
  setBusy(true);
  await nextFrame();
  const text = $("program").value;
  // Results computed with another program are no longer valid.
  if (text !== loadedText) clearResults();
  let res;
  try {
    res = callApi("api_load", text);
  } catch (err) {
    res = { ok: false, error: err.message, warnings: [] };
  }
  if (!res.ok) {
    (res.warnings || []).forEach((w) => message(msgs, "warning", w));
    message(msgs, "error", res.error);
    loadedText = null;
    loadedLines = [];
    $("clauses-box").hidden = true;
    updateLoadState();
    setStatus("Error in the program", "error");
    setBusy(false);
    flash(msgs);
    return false;
  }
  loadedText = text;
  loadedLines = res.lines;
  const plural = (n, w) => `${n} ${w}${n === 1 ? "" : "s"}`;
  message(msgs, "info", `Program loaded at ${now()}: ` +
    `${plural(res.probabilistic, "probabilistic clause")} and ` +
    `${plural(res.normal, "normal clause")}.`);
  (res.warnings || []).forEach((w) => message(msgs, "warning", w));
  $("clauses").textContent = res.clauses.join("\n");
  $("clauses-box").hidden = false;
  updateLoadState();
  revealLabels();
  setStatus("Ready");
  setBusy(false);
  flash(msgs);
  return true;
}

function clearResults() {
  $("results").replaceChildren();
  $("query-messages").replaceChildren();
}

/* Explaining a query */

async function explainQuery() {
  const query = $("query").value.trim();
  const msgs = $("query-messages");
  const results = $("results");
  msgs.replaceChildren();
  results.replaceChildren();
  if (!query) return;
  if (loadedText === null) {
    message(msgs, "error", "No program is loaded: press Load program first.");
    return;
  }
  if ($("program").value !== loadedText) {
    message(msgs, "info", "The program in the editor has not been loaded: " +
      "these explanations refer to the last loaded program.");
  }
  setStatus("Computing\u2026", "busy");
  setBusy(true);
  results.append(el("div", "summary-line muted", `Computing the explanations of ${query}\u2026`));
  await nextFrame();
  const t0 = performance.now();
  let res;
  try {
    res = callApi("api_explain", query);
  } catch (err) {
    res = { ok: false, error: err.message, warnings: [] };
  }
  const ms = Math.round(performance.now() - t0);
  results.replaceChildren();
  setStatus("Ready");
  setBusy(false);
  (res.warnings || []).forEach((w) => message(msgs, "warning", w));
  if (!res.ok) {
    message(msgs, "error", res.error);
    flash(msgs);
    return;
  }
  renderResults(res, results);
  results.append(el("div", "computed muted", `Computed at ${now()} in ${ms} ms.`));
  flash(results);
  results.scrollIntoView({ block: "nearest" });
}

function fmt(p) {
  return (typeof p === "number") ? String(+p.toPrecision(12)) : String(p);
}

function renderResults(res, container) {
  const line = el("div", "summary-line");
  if (res.probability !== null) {
    line.append(document.createTextNode(`P(${res.query}) = `),
                el("span", "p", fmt(res.probability)));
    line.append(document.createTextNode(
      res.total === 0 ? " \u2014 the query has no proofs."
        : ` \u2014 ${res.total} explanation${res.total > 1 ? "s" : ""}, from highest to lowest probability.`));
  } else {
    line.textContent = res.total === 0
      ? (res.complete ? "The query has no proofs." : "No proofs were found.")
      : `${res.total} explanation${res.total > 1 ? "s" : ""}, from highest to lowest probability.`;
  }
  container.append(line);
  if (!res.complete) {
    message(container, "warning",
      "The computation is not complete, so the probability of the query is not given.");
  }
  if (res.total > 1) {
    container.append(el("div", "note muted",
      "The probability of an explanation is that of the worlds where its proof holds. " +
      "Several proofs may hold in the same world, so these probabilities may add up to more than " +
      (res.probability !== null ? "the probability of the query." : "one.")));
  }
  if (res.explanations.length < res.total) {
    message(container, "info", `Only the first ${res.explanations.length} explanations are shown.`);
  }
  res.explanations.forEach((e, i) => container.append(renderExplanation(e, i + 1, res)));
}

function renderExplanation(e, n, res) {
  const art = el("article", "explanation");
  const head = el("header");
  head.append(el("span", "rank", `Explanation ${n}`),
              el("span", "prob", `probability ${fmt(e.probability)}`));
  if (res.probability === null) head.append(el("span", "answer", e.answer));

  const views = el("div", "views");
  const bodies = {};
  const defs = [["nl", "Natural language"], ["and", "AND-tree"], ["choice", "Choice expression"]];
  defs.forEach(([key, label]) => {
    const b = el("button", "secondary" + (key === "nl" ? " active" : ""), label);
    b.type = "button";
    b.addEventListener("click", () => {
      views.querySelectorAll("button").forEach((x) => x.classList.remove("active"));
      b.classList.add("active");
      Object.entries(bodies).forEach(([k, v]) => { v.hidden = (k !== key); });
    });
    views.append(b);
  });
  head.append(views);
  art.append(head);

  bodies.nl = withTools(renderNL(e.nl), "nl-view");
  bodies.and = withTools(renderAnd(e.andtree), "and-view");
  bodies.choice = el("div", "view choice-view");
  bodies.choice.append(el("code", null, e.choice));
  bodies.and.hidden = true;
  bodies.choice.hidden = true;
  art.append(bodies.nl, bodies.and, bodies.choice);
  return art;
}

function withTools(tree, cls) {
  const v = el("div", "view " + cls);
  const tools = el("div", "view-tools");
  const exp = el("button", "secondary", "Expand all");
  const col = el("button", "secondary", "Collapse all");
  exp.type = col.type = "button";
  exp.addEventListener("click", () => v.querySelectorAll("details").forEach((d) => { d.open = true; }));
  col.addEventListener("click", () => v.querySelectorAll("details").forEach((d) => { d.open = false; }));
  tools.append(exp, col);
  v.append(tools, tree);
  return v;
}

/* Natural language: nested, foldable lists (cf. Figure 4 (c)).
   The first level is open; deeper levels are folded. */

function renderNL(nodes) {
  const ul = el("ul", "tree");
  nodes.forEach((n, i) => ul.append(nlNode(n, i > 0 ? "and" : "", 0)));
  return ul;
}

function sentence(prefix, text) {
  const s = el("span", "sentence");
  if (prefix) s.append(el("span", "conn", prefix + " "));
  s.append(document.createTextNode(text));
  return s;
}

function nlNode(node, prefix, depth) {
  const li = el("li");
  if (!node.and && !node.or) {
    li.className = "leaf";
    li.append(sentence(prefix, node.text));
    return li;
  }
  const det = el("details");
  det.open = depth === 0;
  const sum = el("summary");
  sum.append(sentence(prefix, node.text), el("span", "because", " because"));
  det.append(sum);
  const ul = el("ul");
  if (node.and) {
    node.and.forEach((c, i) => ul.append(nlNode(c, i > 0 ? "and" : "", depth + 1)));
  } else {
    node.or.forEach((group, k) => {
      // an empty group (always the last one) reads "or just by chance"
      if (group.length === 0) { ul.append(el("li", "or", "or just by chance")); return; }
      if (k > 0) ul.append(el("li", "or", "or because"));
      group.forEach((s, i) => {
        const item = el("li", "leaf");
        // {but: sentence} reads "but ..." (a rule whose conditions hold did not trigger)
        if (typeof s === "object") item.append(sentence("but", s.but));
        else item.append(sentence(i > 0 ? "and" : "", s));
        ul.append(item);
      });
    });
  }
  det.append(ul);
  li.append(det);
  return li;
}

/* AND-trees (cf. Figure 4 (b)): only negative literals are labeled, with
   q(C_a). Fully open by default. */

function renderAnd(nodes) {
  const ul = el("ul", "tree");
  nodes.forEach((n) => ul.append(andNode(n)));
  return ul;
}

function andLine(node) {
  const s = el("span");
  s.append(el("span", "lit", node.lit));
  if (node.label !== null) s.append(el("span", "label", "   \u21D0  " + node.label));
  return s;
}

function andNode(node) {
  const li = el("li");
  if (node.children.length === 0) {
    li.className = "leaf";
    li.append(andLine(node));
    return li;
  }
  const det = el("details");
  det.open = true;
  const sum = el("summary");
  sum.append(andLine(node));
  det.append(sum);
  const ul = el("ul");
  node.children.forEach((c) => ul.append(andNode(c)));
  det.append(ul);
  li.append(det);
  return li;
}

init();

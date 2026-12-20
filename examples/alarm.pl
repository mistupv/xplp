% Pearl's burglary alarm, the Bayesian network of the ProbLog tutorial
% (https://dtai.cs.kuleuven.be/problog/tutorial/basic/02_bayes.html),
% written in ProbLog syntax, with the conditional probabilities of the
% alarm given as probabilistic rules. The evidence and query declarations
% of the tutorial are omitted (they are not supported).
%
% ?- load_lpad('examples/alarm.pl'), explain_nl(calls(john)).

%!read burglary as: "there was a burglary"
%!read \+ burglary as: "there was no burglary"
%!read earthquake as: "there was an earthquake"
%!read \+ earthquake as: "there was no earthquake"
%!read alarm as: "the alarm went off"
%!read \+ alarm as: "the alarm did not go off"
%!read calls(A) as: "A called"
%!read \+ calls(A) as: "A did not call"
%!hide person/1

0.7::burglary.                                  % c1
0.2::earthquake.                                % c2

0.9::alarm :- burglary, earthquake.             % c3
0.8::alarm :- burglary, \+ earthquake.          % c4
0.1::alarm :- \+ burglary, earthquake.          % c5

0.8::calls(X) :- alarm, person(X).              % c6
0.1::calls(X) :- \+ alarm, person(X).           % c7 (a false call)

person(john).
person(mary).

% The example of Section 4 used to motivate the notation ¬_c a:
% the label of the edge from \+ a is
%   (¬_c1 a ∧ ¬_c2 a) ∨ (¬_c1 a ∧ ¬d) ∨ (¬_c2 a ∧ ¬b) ∨ (¬b ∧ ¬d)
%
% ?- load_lpad('examples/two_rules.pl'), explain(q).

a:0.5 :- b.     % c1
a:0.3 :- d.     % c2
b:0.6.          % c3
d:0.7.          % c4

q :- \+ a.

% Clauses with 2, 3 and 4 alternatives (with and without "none"),
% used to test simp on random choice expressions.
a(X):0.5 ; b(X):0.5 :- d(X).                 % c1: 2 alternatives
e(X):0.3 :- d(X).                            % c2: 2 alternatives (with none)
f(X):0.2 ; g(X):0.3 ; h(X):0.5 :- d(X).      % c3: 3 alternatives
i(X):0.1 ; j(X):0.2 ; k(X):0.3 :- d(X).      % c4: 4 alternatives (with none)
d(1).
d(2).

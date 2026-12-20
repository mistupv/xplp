% A clause with four alternatives (three colors and none), to illustrate
% disjunctions inside explanations.
%
% ?- load_lpad('examples/colors_ann.pl'), explain_nl(mild(b1)).

%!read red(A) as: "A is red"
%!read green(A) as: "A is green"
%!read blue(A) as: "A is blue"
%!read \+ red(A) as: "A is not red"
%!read \+ green(A) as: "A is not green"
%!read \+ blue(A) as: "A is not blue"
%!read strong(A) as: "A has a strong color"
%!read \+ strong(A) as: "A does not have a strong color"
%!read mild(A) as: "A has a mild color"
%!hide ball/1

red(X):0.2 ; green(X):0.3 ; blue(X):0.4 :- ball(X).      % c1
strong(X) :- red(X).
strong(X) :- blue(X).
mild(X) :- ball(X), \+ strong(X).

ball(b1).

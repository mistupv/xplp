% Example 3.1 of the paper (no negation).
%
% ?- load_lpad('examples/covid_pos.pl'), proofs(covid(p1)).
% (the marginal probability of covid(p1) is 0.936)

covid(X):0.9 :- pcr(X).                                          % c1
covid(X):0.4 ; flu(X):0.3 :- contact(X,Y), covid(Y).             % c2

pcr(p1).
pcr(p2).
contact(p1,p2).
person(p1).
person(p2).
person(p3).

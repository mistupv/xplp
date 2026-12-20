% Running example of the paper (Examples 3.4 and 3.13).
% The probabilistic clauses are numbered c1,...,c6 in order of appearance.
%
% ?- load_lpad('examples/covid.pl'), proofs(covid(p1)).

covid(X):0.9 :- pcr(X).                                          % c1
covid(X):0.4 ; flu(X):0.3 :- contact(X,Y), covid(Y), \+ protected(X). % c2
ffp2(X):0.3 ; surgical(X):0.4 ; cloth(X):0.1 :- person(X).        % c3
vaccinated(X):0.8 :- person(X).                                  % c4
vulnerable(X):0.6 :- \+ young(X).                                % c5
young(X):0.2 ; adult(X):0.5 :- person(X).                        % c6

protected(X) :- ffp2(X).
protected(X) :- vaccinated(X), \+ vulnerable(X).

pcr(p1).
pcr(p2).
contact(p1,p2).
person(p1).
person(p2).
person(p3).

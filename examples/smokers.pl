% Friends and smokers, as in the ProbLog tutorial
% (https://dtai.cs.kuleuven.be/problog/tutorial/basic/05_smokers.html),
% written in ProbLog syntax (without the query declarations).
% A person smokes because of stress or because a friend who smokes
% influences them; smoking may cause asthma.
%
% ?- load_lpad('examples/smokers.pl'), explain_nl(\+ smokes(angelika)).

%!read stress(A) as: "A is stressed"
%!read \+ stress(A) as: "A is not stressed"
%!read influences(A,B) as: "A influences B"
%!read \+ influences(A,B) as: "A does not influence B"
%!read smokes(A) as: "A smokes"
%!read \+ smokes(A) as: "A does not smoke"
%!read asthma(A) as: "A has asthma"
%!read \+ asthma(A) as: "A does not have asthma"
%!read friend(A,B) as: "A is a friend of B"
%!hide person/1

person(angelika).
person(joris).
person(jonas).
person(dimitar).

friend(joris, jonas).
friend(joris, angelika).
friend(joris, dimitar).
friend(angelika, jonas).

0.3::stress(X) :- person(X).                          % c1
0.2::influences(X,Y) :- person(X), person(Y).         % c2

smokes(X) :- stress(X).
smokes(X) :- friend(X,Y), influences(Y,X), smokes(Y).

0.4::asthma(X) :- smokes(X).                          % c3

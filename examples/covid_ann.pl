% Running example of the paper (Examples 3.6 and 3.17), with annotations
% for generating natural language explanations (Section 4).
%
% Annotations have the form
%
%   %!read p(A1,...,An) as: "sentence"
%   %!read \+ p(A1,...,An) as: "sentence"   (optional, for negated atoms)
%   %!hide p/n                              (omit p/n in explanations)
%
% where A1,...,An are distinct variables that can occur in the sentence;
% when explaining an atom p(t1,...,tn), each Ai is replaced by ti.
%
% ?- load_lpad('examples/covid_ann.pl'), explain_nl(covid(p1)).

%!read covid(A) as: "A has covid-19"
%!read flu(A) as: "A has the flu"
%!read ffp2(A) as: "A wore an FFP2 mask"
%!read surgical(A) as: "A wore a surgical mask"
%!read cloth(A) as: "A wore a cloth mask"
%!read vaccinated(A) as: "A was vaccinated"
%!read vulnerable(A) as: "A is vulnerable"
%!read young(A) as: "A is young"
%!read adult(A) as: "A is an adult"
%!read protected(A) as: "A was protected"
%!read pcr(A) as: "the PCR test of A was positive"
%!read contact(A,B) as: "A had contact with B"
%!read person(A) as: "A is a person"

%!read \+ covid(A) as: "A does not have covid-19"
%!read \+ flu(A) as: "A does not have the flu"
%!read \+ ffp2(A) as: "A didn't wear an FFP2 mask"
%!read \+ surgical(A) as: "A didn't wear a surgical mask"
%!read \+ cloth(A) as: "A didn't wear a cloth mask"
%!read \+ vaccinated(A) as: "A was not vaccinated"
%!read \+ vulnerable(A) as: "A is not vulnerable"
%!read \+ young(A) as: "A is not young"
%!read \+ adult(A) as: "A is not an adult"
%!read \+ protected(A) as: "A was not protected"
%!read \+ pcr(A) as: "the PCR test of A was not positive"
%!read \+ contact(A,B) as: "A had no contact with B"

%!hide person/1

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

% A toy model of the decisions of a bank on loan applications, in the
% spirit of the "right to explanation" for algorithmic decisions: the
% information about the applicants is uncertain, and the explanations
% show why a loan is (or is not) approved.
%
% ?- load_lpad('examples/loan.pl'), explain_nl(approved(ann)).

%!read employed(A) as: "A is employed"
%!read owns_house(A) as: "A owns a house"
%!read has_debts(A) as: "A has other debts"
%!read stable_job(A) as: "A has a stable job"
%!read \+ stable_job(A) as: "A does not have a stable job"
%!read high_income(A) as: "A has a high income"
%!read \+ high_income(A) as: "A does not have a high income"
%!read low_income(A) as: "A has a low income"
%!read \+ low_income(A) as: "A does not have a low income"
%!read late_payments(A) as: "A has a record of late payments"
%!read \+ late_payments(A) as: "A has no record of late payments"
%!read collateral(A) as: "A can offer collateral"
%!read \+ collateral(A) as: "A cannot offer collateral"
%!read risky(A) as: "A is a risky applicant"
%!read \+ risky(A) as: "A is not a risky applicant"
%!read approved(A) as: "the loan of A is approved"
%!read \+ approved(A) as: "the loan of A is not approved"
%!hide applicant/1

stable_job(X):0.8 :- employed(X).                             % c1
high_income(X):0.3 ; low_income(X):0.3 :- employed(X).         % c2
late_payments(X):0.1 :- applicant(X), \+ has_debts(X).         % c3
late_payments(X):0.5 :- applicant(X), has_debts(X).            % c4

collateral(X) :- owns_house(X).

risky(X) :- late_payments(X), \+ high_income(X).
risky(X) :- \+ stable_job(X), \+ collateral(X).
risky(X) :- low_income(X), \+ collateral(X).

approved(X) :- applicant(X), \+ risky(X).

applicant(ann).
applicant(bob).
employed(ann).
employed(bob).
owns_house(bob).
has_debts(bob).

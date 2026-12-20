% Pearl's burglary alarm, as in the ProbLog tutorial on Bayesian networks
% (https://dtai.cs.kuleuven.be/problog/tutorial/basic/02_bayes.html),
% written in ProbLog syntax. The evidence and query declarations of the
% tutorial are omitted (they are not supported).
%
% ?- load_lpad('examples/alarm.pl'), explain_nl(calls(john)).

%!read burglary as: "there was a burglary"
%!read \+ burglary as: "there was no burglary"
%!read earthquake as: "there was an earthquake"
%!read \+ earthquake as: "there was no earthquake"
%!read alarm as: "the alarm went off"
%!read \+ alarm as: "the alarm did not go off"
%!read alarm_bq as: "the alarm reacts to a burglary during an earthquake"
%!read \+ alarm_bq as: "the alarm does not react to a burglary during an earthquake"
%!read alarm_b as: "the alarm reacts to a burglary"
%!read \+ alarm_b as: "the alarm does not react to a burglary"
%!read alarm_q as: "the alarm reacts to an earthquake"
%!read \+ alarm_q as: "the alarm does not react to an earthquake"
%!read calls(A) as: "A called"
%!read \+ calls(A) as: "A did not call"
%!hide person/1

0.7::burglary.                                  % c1
0.2::earthquake.                                % c2

0.9::alarm_bq.                                  % c3
0.8::alarm_b.                                   % c4
0.1::alarm_q.                                   % c5

alarm :- burglary, earthquake, alarm_bq.
alarm :- burglary, \+ earthquake, alarm_b.
alarm :- \+ burglary, earthquake, alarm_q.

0.8::calls(X) :- alarm, person(X).              % c6
0.1::calls(X) :- \+ alarm, person(X).           % c7 (a false call)

person(john).
person(mary).

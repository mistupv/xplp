% A small power distribution network: a power plant p feeds the
% substations s1, s2 and s3 and the houses h1 and h2 through lines that
% may be down; house h1 also has a backup generator. A house suffers a
% power outage when no power reaches it.
%
%          p --> s1 --> s3 --> h1
%          |             ^
%          +---> s2 -----+
%                 |
%                 +----------> h2
%
% ?- load_lpad('examples/power_grid.pl'), explain_nl(outage(h1)).

%!read running(A) as: "the power plant A is running"
%!read \+ running(A) as: "the power plant A is not running"
%!read works(A,B) as: "the line from A to B works"
%!read \+ works(A,B) as: "the line from A to B is down"
%!read backup(A) as: "the backup generator of A works"
%!read \+ backup(A) as: "the backup generator of A does not work"
%!read powered(A) as: "A has power"
%!read \+ powered(A) as: "A has no power"
%!read outage(A) as: "there is a power outage at A"
%!read \+ outage(A) as: "there is no power outage at A"
%!hide plant/1, house/1

running(X):0.99 :- plant(X).                    % c1

works(p, s1):0.95.                              % c2
works(p, s2):0.9.                               % c3
works(s1, s3):0.8.                              % c4
works(s2, s3):0.85.                             % c5
works(s3, h1):0.9.                              % c6
works(s2, h2):0.95.                             % c7

backup(h1):0.3.                                 % c8

powered(X) :- plant(X), running(X).
powered(X) :- backup(X).
powered(Y) :- works(X, Y), powered(X).

outage(X) :- house(X), \+ powered(X).

plant(p).
house(h1).
house(h2).

module

@[expose] public section

namespace Vienna27B.RationalCertificate

def unitScale : Nat := 1000000000000000000

def coefficients : List Nat :=
  [261799387799149436, 75362478042395396, 19606915981199828, 4954856459878944,
   1242203718580922, 310774174774913, 77707647339732, 19427797636887,
   4857004894180, 1214254694789, 303563890746, 75890986254, 18972747411,
   4743186905, 1185796729, 296449182, 74112295]

def rise (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rise a n * (a+n)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def denom (d : Nat) : Nat := 2*d^33*rise (d+1) 34

def momentNum (d k j : Nat) : Nat :=
  d * rise (d-k+1) j * rise (d+j+2) (33-j)

def posNum (d k j : Nat) : Nat :=
  2*(d-k)^j*d^(33-j)*rise (d+1) 34 + d^32*j*(j+1)*momentNum d k (j-1)

def negNum (d k j : Nat) : Nat :=
  d^32*(2*d+(j+1)*(j+2))*momentNum d k j

def part (f : Nat → Nat → Nat → Nat) (d k : Nat) : Nat :=
  total (fun i => coefficients[i]! * f d k (2*i+1)) 17 / denom d

def radius (d : Nat) : Nat :=
  6*(2*(d+1)+1296)*unitScale / (4^18*(d+1)) + 10000

def partList (f : Nat → Nat → Nat → Nat) (d : Nat) : List Nat :=
  (List.range d).map (part f d)

def skewPos (d k : Nat) := (partList posNum d).getD (d-k) 0 + (partList negNum d).getD k 0

def dist (a b : Nat) := (a-b)+(b-a)

def tri (d i j k : Nat) : Nat :=
  dist (skewPos d i + skewPos d j + skewPos d (d-k))
    (skewPos d (d-i) + skewPos d (d-j) + skewPos d k) + 6*radius d

def incidence (d m : Nat) : Nat :=
  total (fun i => tri d (i+1) (m-(i+1)) m) (m-1) +
  total (fun i => tri d m (i+1) (m+(i+1))) (d-m-1)

def skewSum (d : Nat) : Nat :=
  total (fun i => dist (skewPos d (i+1)) (skewPos d (d-(i+1))) + 2 * radius d) (d-1)

def charge (d m : Nat) : Nat :=
  if d < 27 then incidence d m
  else d * (dist (skewPos d m) (skewPos d (d-m)) + 2*radius d) + 2 * skewSum d

def bound (d m : Nat) : Bool :=
  Nat.blt
    (3 * (2176119*d*unitScale + 10000000*(d+1)*
      (d*((partList negNum d).getD m 0 + radius d) + 2*charge d m)))
    (10000000*d*(unitScale + 3*(d+1)*(partList posNum d).getD m 0))

def checkRow (d : Nat) := (List.range' 1 (d-1)).all (bound d)

end Vienna27B.RationalCertificate

import Pivot.Cycle
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
variable {X Y Z : Type} {P : Arr X Y Z}

-- Two roles on one ordered pair would force a forbidden rectangle or a dual failure.
theorem excl01 (hg : Good P) (p q : Cell X Y Z)
    (h : Four P p q) (k : Five P p q) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := u3
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_0 : P (r.1,s.2.1,q.2.2) := Classical.byContradiction (fun s0_0 => hg.planeZ q.2.2 r.1 s.1 q.2.1 s.2.1 h2111 h3111 s0_0 h3121)
    let hs0_6 : P (r.1,q.2.1,s.2.2) := Classical.byContradiction (fun s0_6 => hg.planeY q.2.1 q.1 r.1 s.2.2 p.2.2 h3222 h2110 h3220 s0_6)
    let hs0_9 : P (q.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_9 => hg.planeX q.1 q.2.1 r.2.1 s.2.2 r.2.2 h3222 h2222 h2212 s0_9)
    let hs0_11 : P (p.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_11 => hg.planeX p.1 q.2.1 r.2.1 s.2.2 r.2.2 h3022 h2022 h2012 s0_11)
    let hs0_12 : P (r.1,p.2.1,s.2.2) := Classical.byContradiction (fun s0_12 => hg.dual p.1 r.1 q.2.1 p.2.1 p.2.2 s.2.2 h3020 s0_12 h3022 h3000 h3002 h2110 hs0_6 h2100)
    let hs0_15 : P (r.1,s.2.1,s.2.2) := Classical.byContradiction (fun s0_15 => hg.planeX r.1 p.2.1 s.2.1 s.2.2 q.2.2 hs0_12 hs0_0 h2101 s0_15)
    let hs0_17 : ¬P (r.1,r.2.1,s.2.2) := (fun s0_17 => hg.dual q.1 r.1 s.2.1 r.2.1 s.2.2 q.2.2 h3212 h2121 h3211 hs0_9 h2221 hs0_15 hs0_0 s0_17)
    hg.planeZ s.2.2 p.1 r.1 r.2.1 s.2.1 hs0_11 hs0_15 h3012 hs0_17

theorem excl02 (hg : Good P) (p q : Cell X Y Z)
    (h : Four P p q) (k : Four (turn P) (spin p) (spin q)) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin (spin u3))
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_1 : P (r.1,q.2.1,s.2.2) := Classical.byContradiction (fun s0_1 => hg.planeY q.2.1 r.1 s.1 q.2.2 s.2.2 h2111 h3222 s0_1 h3212)
    let hs0_5 : P (r.1,p.2.1,s.2.2) := Classical.byContradiction (fun s0_5 => hg.dual r.1 s.1 p.2.1 q.2.1 s.2.2 p.2.2 s0_5 h3202 h2100 hs0_1 h2110 h3022 h3002 h3222)
    hg.planeY p.2.1 p.1 r.1 r.2.2 s.2.2 h2002 hs0_5 h3020 h2102

theorem excl03 (hg : Good P) (p q : Cell X Y Z)
    (h : Four P p q) (k : Five (turn P) (spin p) (spin q)) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin (spin u3))
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    hg.dual r.1 s.1 p.2.1 q.2.1 q.2.2 p.2.2 h2101 h3202 h2100 h2111 h2110 h3022 h3002 h3222

theorem excl04 (hg : Good P) (p q : Cell X Y Z)
    (h : Four P p q) (k : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_0 : P (r.1,s.2.1,p.2.2) := Classical.byContradiction (fun s0_0 => hg.planeZ p.2.2 r.1 s.1 q.2.1 s.2.1 h2110 h3022 s0_0 h3021)
    let hs0_1 : P (r.1,s.2.1,q.2.2) := Classical.byContradiction (fun s0_1 => hg.dual r.1 s.1 s.2.1 q.2.1 q.2.2 p.2.2 s0_1 h3021 hs0_0 h2111 h2110 h3222 h3022 h3221)
    hg.planeZ q.2.2 q.1 r.1 r.2.1 s.2.1 h2221 hs0_1 h3212 h2121

theorem excl05 (hg : Good P) (p q : Cell X Y Z)
    (h : Four P p q) (k : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_5 : P (r.1,p.2.1,s.2.2) := Classical.byContradiction (fun s0_5 => hg.planeY p.2.1 r.1 s.1 p.2.2 s.2.2 h2100 h3110 s0_5 h3010)
    let hs0_6 : P (r.1,s.2.1,p.2.2) := Classical.byContradiction (fun s0_6 => hg.planeZ p.2.2 q.1 r.1 s.2.1 q.2.1 h3022 h2110 h3021 s0_6)
    let hs0_9 : P (q.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_9 => hg.planeX q.1 r.2.1 s.2.1 r.2.2 p.2.2 h2222 h3022 h2220 s0_9)
    let hs0_10 : P (r.1,s.2.1,q.2.2) := Classical.byContradiction (fun s0_10 => hg.dual q.1 r.1 q.2.1 s.2.1 p.2.2 q.2.2 h3021 s0_10 h3221 h3022 h3222 h2110 h2111 hs0_6)
    let hs0_13 : P (r.1,s.2.1,s.2.2) := Classical.byContradiction (fun s0_13 => hg.planeX r.1 p.2.1 s.2.1 s.2.2 q.2.2 hs0_5 hs0_10 h2101 s0_13)
    let hs0_15 : P (r.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_15 => hg.planeY s.2.1 q.1 r.1 r.2.2 s.2.2 hs0_9 hs0_13 h3122 s0_15)
    let hs0_16 : ¬P (p.1,s.2.1,r.2.2) := (fun s0_16 => hg.dual p.1 r.1 s.2.1 p.2.1 s.2.2 r.2.2 h3102 h2102 s0_16 h3100 h2002 hs0_13 hs0_15 hs0_5)
    hg.planeZ r.2.2 p.1 q.1 p.2.1 s.2.1 h2002 hs0_9 hs0_16 h2202

theorem excl12 (hg : Good P) (p q : Cell X Y Z)
    (h : Five P p q) (k : Four (turn P) (spin p) (spin q)) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin (spin u3))
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_3 : P (r.1,s.2.1,q.2.2) := Classical.byContradiction (fun s0_3 => hg.planeZ q.2.2 p.1 r.1 s.2.1 r.2.1 h3110 h2111 h2011 s0_3)
    let hs0_4 : P (r.1,s.2.1,p.2.2) := Classical.byContradiction (fun s0_4 => hg.planeX r.1 p.2.1 s.2.1 p.2.2 q.2.2 h2100 hs0_3 h2101 s0_4)
    let hs0_6 : P (s.1,q.2.1,r.2.2) := Classical.byContradiction (fun s0_6 => hg.planeY q.2.1 p.1 s.1 r.2.2 s.2.2 h2022 h3222 h3220 s0_6)
    let hs0_7 : P (s.1,p.2.1,r.2.2) := Classical.byContradiction (fun s0_7 => hg.planeX s.1 p.2.1 q.2.1 p.2.2 r.2.2 h3002 hs0_6 s0_7 h3202)
    let hs0_11 : P (p.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_11 => hg.planeX p.1 q.2.1 s.2.1 r.2.2 q.2.2 h2022 h3110 h3210 s0_11)
    let hs0_12 : P (q.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_12 => hg.dual p.1 q.1 q.2.1 s.2.1 q.2.2 r.2.2 h3210 s0_12 h2022 h3110 hs0_11 h3211 h2222 h3111)
    let hs0_13 : P (s.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_13 => hg.planeZ r.2.2 q.1 s.1 s.2.1 p.2.1 hs0_12 hs0_7 h2202 s0_13)
    let hs0_15 : P (r.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_15 => hg.planeY s.2.1 r.1 s.1 q.2.2 r.2.2 hs0_3 hs0_13 s0_15 h3112)
    hg.dual r.1 s.1 p.2.1 s.2.1 r.2.2 p.2.2 h2102 h3102 h2100 hs0_15 hs0_4 hs0_7 h3002 hs0_13

theorem excl13 (hg : Good P) (p q : Cell X Y Z)
    (h : Five P p q) (k : Five (turn P) (spin p) (spin q)) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin (spin u3))
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_1 : P (s.1,r.2.1,q.2.2) := Classical.byContradiction (fun s0_1 => hg.planeZ q.2.2 r.1 s.1 r.2.1 q.2.1 h2111 h3222 h2121 s0_1)
    let hs0_5 : P (s.1,r.2.1,p.2.2) := Classical.byContradiction (fun s0_5 => hg.dual r.1 s.1 p.2.1 r.2.1 q.2.2 p.2.2 h2101 s0_5 h2100 h2111 h2110 h3022 h3002 hs0_1)
    hg.planeZ p.2.2 p.1 s.1 s.2.1 r.2.1 h3100 hs0_5 h2010 h3102

theorem excl14 (hg : Good P) (p q : Cell X Y Z)
    (h : Five P p q) (k : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    hg.dual p.1 q.1 q.2.1 p.2.1 s.2.2 r.2.2 h3101 h2202 h2022 h3100 h2002 h3111 h2222 h3110

theorem excl15 (hg : Good P) (p q : Cell X Y Z)
    (h : Five P p q) (k : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := u2
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_0 : ¬P (r.1,s.2.1,q.2.2) := (fun s0_0 => hg.planeZ q.2.2 r.1 s.1 s.2.1 q.2.1 s0_0 h3211 h2121 h3212)
    let hs0_11 : P (r.1,s.2.1,p.2.2) := Classical.byContradiction (fun s0_11 => hg.planeZ p.2.2 q.1 r.1 s.2.1 r.2.1 h3022 h2110 h2210 s0_11)
    hg.dual q.1 r.1 r.2.1 s.2.1 p.2.2 q.2.2 h2210 hs0_0 h2211 h3022 h3222 h2110 h2111 hs0_11

theorem excl23 (hg : Good P) (p q : Cell X Y Z)
    (h : Four (turn P) (spin p) (spin q)) (k : Five (turn P) (spin p) (spin q)) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin (spin u2))
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin (spin u3))
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_2 : P (s.1,q.2.1,r.2.2) := Classical.byContradiction (fun s0_2 => hg.planeY q.2.1 r.1 s.1 r.2.2 q.2.2 h2222 h3222 h2212 s0_2)
    let hs0_6 : P (s.1,r.2.1,q.2.2) := Classical.byContradiction (fun s0_6 => hg.planeZ q.2.2 q.1 s.1 r.2.1 p.2.1 h2111 h3022 h3021 s0_6)
    let hs0_7 : P (q.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_7 => hg.planeX q.1 r.2.1 s.2.1 q.2.2 s.2.2 h2111 h3111 s0_7 h3121)
    let hs0_12 : P (s.1,r.2.1,p.2.2) := Classical.byContradiction (fun s0_12 => hg.dual p.1 s.1 p.2.1 r.2.1 q.2.2 p.2.2 h3020 s0_12 h3000 h2110 h2100 h3022 h3002 hs0_6)
    let hs0_13 : P (s.1,r.2.1,r.2.2) := Classical.byContradiction (fun s0_13 => hg.planeX s.1 q.2.1 r.2.1 r.2.2 p.2.2 hs0_2 hs0_12 h3202 s0_13)
    let hs0_17 : P (s.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_17 => hg.planeY r.2.1 q.1 s.1 s.2.2 r.2.2 hs0_7 hs0_13 h2121 s0_17)
    hg.dual q.1 s.1 r.2.1 q.2.1 r.2.2 s.2.2 h2121 h3212 hs0_7 h2221 h3211 hs0_13 hs0_17 hs0_2

theorem excl24 (hg : Good P) (p q : Cell X Y Z)
    (h : Four (turn P) (spin p) (spin q)) (k : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin (spin u2))
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_6 : ¬P (s.1,r.2.1,p.2.2) := (fun s0_6 => hg.planeZ p.2.2 r.1 s.1 p.2.1 r.2.1 h2002 s0_6 h2102 h3020)
    let hs0_8 : P (s.1,r.2.1,q.2.2) := Classical.byContradiction (fun s0_8 => hg.planeZ q.2.2 q.1 s.1 r.2.1 s.2.1 h2111 h3222 h3212 s0_8)
    hg.dual p.1 s.1 s.2.1 r.2.1 q.2.2 p.2.2 h3202 hs0_6 h3002 h2110 h2100 h3222 h3022 hs0_8

theorem excl25 (hg : Good P) (p q : Cell X Y Z)
    (h : Four (turn P) (spin p) (spin q)) (k : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin (spin u2))
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    hg.dual p.1 q.1 s.2.1 r.2.1 q.2.2 p.2.2 h3202 h2101 h3002 h2110 h2100 h3222 h3022 h2111

theorem excl34 (hg : Good P) (p q : Cell X Y Z)
    (h : Five (turn P) (spin p) (spin q)) (k : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin (spin u2))
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_5 : P (r.1,s.2.1,p.2.2) := Classical.byContradiction (fun s0_5 => hg.planeZ p.2.2 r.1 s.1 p.2.1 s.2.1 h2002 h3022 s0_5 h3020)
    let hs0_6 : P (r.1,p.2.1,s.2.2) := Classical.byContradiction (fun s0_6 => hg.planeY p.2.1 q.1 r.1 s.2.2 q.2.2 h3110 h2022 h3210 s0_6)
    let hs0_9 : P (q.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_9 => hg.planeX q.1 p.2.1 r.2.1 s.2.2 r.2.2 h3110 h2111 h2011 s0_9)
    let hs0_10 : P (r.1,q.2.1,s.2.2) := Classical.byContradiction (fun s0_10 => hg.dual q.1 r.1 p.2.1 q.2.1 q.2.2 s.2.2 h3210 s0_10 h3110 h3211 h3111 h2022 hs0_6 h2222)
    let hs0_13 : P (r.1,s.2.1,s.2.2) := Classical.byContradiction (fun s0_13 => hg.planeX r.1 q.2.1 s.2.1 s.2.2 p.2.2 hs0_10 hs0_5 h2202 s0_13)
    let hs0_15 : P (r.1,r.2.1,s.2.2) := Classical.byContradiction (fun s0_15 => hg.planeZ s.2.2 q.1 r.1 r.2.1 s.2.1 hs0_9 hs0_13 h3112 s0_15)
    let hs0_16 : ¬P (p.1,r.2.1,s.2.2) := (fun s0_16 => hg.dual p.1 r.1 s.2.1 r.2.1 s.2.2 p.2.2 h3102 h2102 h3002 s0_16 h2100 hs0_13 hs0_5 hs0_15)
    hg.planeX p.1 p.2.1 r.2.1 s.2.2 r.2.2 h3100 h2110 h2010 hs0_16

theorem excl35 (hg : Good P) (p q : Cell X Y Z)
    (h : Five (turn P) (spin p) (spin q)) (k : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin (spin u2))
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_2 : P (r.1,p.2.1,s.2.2) := Classical.byContradiction (fun s0_2 => hg.planeY p.2.1 r.1 s.1 q.2.2 s.2.2 h2022 h3110 s0_2 h3210)
    let hs0_3 : P (r.1,q.2.1,s.2.2) := Classical.byContradiction (fun s0_3 => hg.dual r.1 s.1 q.2.1 p.2.1 s.2.2 q.2.2 s0_3 h3210 h2222 hs0_2 h2022 h3111 h3211 h3110)
    hg.planeY q.2.1 q.1 r.1 r.2.2 s.2.2 h2211 hs0_3 h3121 h2212

theorem excl45 (hg : Good P) (p q : Cell X Y Z)
    (h : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) (k : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : False := by
  obtain ⟨u2, h⟩ := h
  let r : Cell X Y Z := (spin u2)
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  obtain ⟨u3, k⟩ := k
  let s : Cell X Y Z := (spin u3)
  rcases k with ⟨h3000,h3001,h3002,h3010,h3011,h3012,h3020,h3021,h3022,h3100,h3101,h3102,h3110,h3111,h3112,h3120,h3121,h3122,h3200,h3201,h3202,h3210,h3211,h3212,h3220,h3221,h3222⟩
  exact
    let hs0_3 : P (r.1,s.2.1,q.2.2) := Classical.byContradiction (fun s0_3 => hg.planeZ q.2.2 q.1 r.1 s.2.1 r.2.1 h3222 h2222 h2212 s0_3)
    let hs0_6 : P (s.1,q.2.1,r.2.2) := Classical.byContradiction (fun s0_6 => hg.planeY q.2.1 q.1 s.1 r.2.2 s.2.2 h2111 h3111 h3121 s0_6)
    let hs0_10 : P (q.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_10 => hg.planeX q.1 q.2.1 s.2.1 r.2.2 p.2.2 h2111 h3022 h3021 s0_10)
    let hs0_12 : P (p.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_12 => hg.dual p.1 q.1 s.2.1 p.2.1 r.2.2 p.2.2 s0_12 h3020 h3002 h2100 h3000 hs0_10 h3022 h2110)
    let hs0_13 : P (s.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_13 => hg.planeZ r.2.2 p.1 s.1 s.2.1 q.2.1 hs0_12 hs0_6 h2101 s0_13)
    let hs0_15 : P (r.1,s.2.1,r.2.2) := Classical.byContradiction (fun s0_15 => hg.planeY s.2.1 r.1 s.1 q.2.2 r.2.2 hs0_3 hs0_13 s0_15 h3212)
    hg.dual r.1 s.1 q.2.1 s.2.1 r.2.2 q.2.2 h2121 h3212 h2221 hs0_15 hs0_3 hs0_6 h3211 hs0_13

theorem role0 {p q : Cell X Y Z} (h : Four P p q) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2211,h2001,h2010,h2011,h2200,h2201,h2210⟩

theorem role1 {p q : Cell X Y Z} (h : Five P p q) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2221,h2001,h2020,h2021,h2200,h2201,h2220⟩

theorem role2 {p q : Cell X Y Z} (h : Four (turn P) (spin p) (spin q)) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2211,h2010,h2200,h2210,h2001,h2011,h2201⟩

theorem role3 {p q : Cell X Y Z} (h : Five (turn P) (spin p) (spin q)) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2221,h2020,h2200,h2220,h2001,h2021,h2201⟩

theorem role4 {p q : Cell X Y Z} (h : Four (turn (turn P)) (spin (spin p)) (spin (spin q))) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2211,h2200,h2001,h2201,h2010,h2210,h2011⟩

theorem role5 {p q : Cell X Y Z} (h : Five (turn (turn P)) (spin (spin p)) (spin (spin q))) : Opp P p q := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h2000,h2001,h2002,h2010,h2011,h2012,h2020,h2021,h2022,h2100,h2101,h2102,h2110,h2111,h2112,h2120,h2121,h2122,h2200,h2201,h2202,h2210,h2211,h2212,h2220,h2221,h2222⟩
  exact ⟨h2000,h2221,h2200,h2001,h2201,h2020,h2220,h2021⟩

theorem disjoint_roles (hg : Good P) (p q : Cell X Y Z) :
    (if Four P p q then (1:ℝ) else 0) +
    (if Five P p q then (1:ℝ) else 0) +
    (if Four (turn P) (spin p) (spin q) then (1:ℝ) else 0) +
    (if Five (turn P) (spin p) (spin q) then (1:ℝ) else 0) +
    (if Four (turn (turn P)) (spin (spin p)) (spin (spin q)) then (1:ℝ) else 0) +
    (if Five (turn (turn P)) (spin (spin p)) (spin (spin q)) then (1:ℝ) else 0) ≤
    (if Opp P p q then (1:ℝ) else 0) := by
  by_cases h0 : Four P p q
  · norm_num [role0 h0, h0, show ¬ Five P p q from excl01 hg p q h0, show ¬ Four (turn P) (spin p) (spin q) from excl02 hg p q h0, show ¬ Five (turn P) (spin p) (spin q) from excl03 hg p q h0, show ¬ Four (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl04 hg p q h0, show ¬ Five (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl05 hg p q h0]
  by_cases h1 : Five P p q
  · norm_num [role1 h1, h0, h1, show ¬ Four (turn P) (spin p) (spin q) from excl12 hg p q h1, show ¬ Five (turn P) (spin p) (spin q) from excl13 hg p q h1, show ¬ Four (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl14 hg p q h1, show ¬ Five (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl15 hg p q h1]
  by_cases h2 : Four (turn P) (spin p) (spin q)
  · norm_num [role2 h2, h0, h1, h2, show ¬ Five (turn P) (spin p) (spin q) from excl23 hg p q h2, show ¬ Four (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl24 hg p q h2, show ¬ Five (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl25 hg p q h2]
  by_cases h3 : Five (turn P) (spin p) (spin q)
  · norm_num [role3 h3, h0, h1, h2, h3, show ¬ Four (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl34 hg p q h3, show ¬ Five (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl35 hg p q h3]
  by_cases h4 : Four (turn (turn P)) (spin (spin p)) (spin (spin q))
  · norm_num [role4 h4, h0, h1, h2, h3, h4, show ¬ Five (turn (turn P)) (spin (spin p)) (spin (spin q)) from excl45 hg p q h4]
  by_cases h5 : Five (turn (turn P)) (spin (spin p)) (spin (spin q))
  · norm_num [role5 h5, h0, h1, h2, h3, h4, h5]
  simp only [h0,h1,h2,h3,h4,h5,if_false]
  split <;> norm_num

end Ferrers.Stab.Pivot

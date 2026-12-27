import BBM.Squares.Approximation.Windows

/-!
# Common divisors and logarithmic sums
-/

namespace BBM.Squares

section

namespace Approximation.Divisors

def table : List (ℚ × ℤ) := [
    (19/3775, 47452),
    (1079/212500, 2974),
    (193/32750, 1073),
    (19/2550, 20),
    (107/14160, 8642),
    (19/2425, 15669),
    (277/35000, 4741),
    (19/1925, 49691),
    (19/1350, 23518),
    (107/4800, 54296),
    (2277/98000, 16390),
    (67/2880, 84999),
    (107/4080, 79561),
    (107/3640, 33720),
    (1/34, 4663),
    (2277/73000, 13590),
    (1079/33750, 14176),
    (723/22000, 33286),
    (19/575, 9627),
    (1/30, 8660),
    (31/825, 19690),
    (1079/27750, 30709),
    (3/76, 1553),
    (1079/26250, 99752),
    (107/2600, 19560),
    (22/525, 829),
    (421/9000, -106242),
    (83/1750, -27082),
    (19/400, -21995),
    (241/5000, -497),
    (44/875, -21399),
    (253/5000, -7348),
    (107/1920, 33175),
    (2277/38000, 60286),
    (3/50, -66957),
    (107/1560, 12607),
    (11/150, 48373),
    (1079/13750, -575),
    (13/160, -67428),
    (193/2250, -7758),
    (31/350, -43623),
    (107/1200, -39714),
    (67/720, -85002),
    (759/8000, -21997),
    (1079/11000, 25061),
    (1079/10500, 83353),
    (107/1040, 50365),
    (31/300, 43339),
    (107/1000, 95961),
    (1079/8750, -99755),
    (1/8, -248),
    (22/175, -32001),
    (1079/8250, -69648),
    (107/800, -65064),
    (1079/7500, 183353),
    (723/5000, -50796),
    (11/75, 66147),
    (107/720, 66708),
    (3/20, 10329),
    (19/125, 1290),
    (31/200, -93687),
    (1277/8000, 99999),
    (1079/6750, -100001),
    (83/500, -98332),
    (1079/6250, -32001),
    (107/600, 39711),
    (421/2250, 99999),
    (3/16, 245),
    (19/100, 58371),
    (107/560, 83353),
    (1079/5500, -68002),
    (1079/5250, -83356),
    (107/520, -62976),
    (31/150, -37027),
    (11/50, 1645),
    (107/480, -66711),
    (2277/10000, -1648),
    (1079/4500, -16647),
    (6/25, -16647),
    (19/75, 14975),
    (193/750, 85022),
    (107/400, 183353),
    (277/1000, -100001),
    (1079/3750, -183356),
    (22/75, -83356),
    (3/10, -10332),
    (31/100, -6316),
    (83/250, 99999),
    (107/320, -100001),
    (19/50, 31998),
    (1079/2750, 67999),
    (1079/2500, -100001),
    (11/25, -1648),
    (2277/5000, 84999),
    (1079/2250, 16644),
    (107/200, -100001),
    (31/50, 99999),
    (107/160, 83353),
    (1079/1500, -83356),
    (19/25, -100001),
    (1079/1250, 99999),
    (107/80, -83356),
    (1079/750, 83353)]

def weightPairs : List (ℚ × ℚ) :=
  let v := table.map fun (d,t) => (d, (t:ℚ)/100000)
  (1/201, -201 * (v.map fun (d,t) => d*t).sum) :: v

def lower : ℚ := 1/200
def upper : ℚ := 3/2

end Approximation.Divisors
end

section
namespace Approximation.Divisors

/-- The final row is the only one for which the common divisor must exceed one. -/
def lastWindow (N : ℚ) (hn : 8000000 ≤ N) : Window := Window.ofRow 4 N hn

def LastDivisor : Prop :=
  ∀ (N : ℚ) (hn : 8000000 ≤ N), 10^17 ≤ N →
  ∃ Ω : ℕ, Odd Ω ∧ (lastWindow N hn).CommonDivisor Ω ∧
    0.330*(N:ℝ) ≤ Real.logb 2 Ω

end Approximation.Divisors
end

section
namespace Approximation.Divisors

def trim : ℚ := 1/10000000000

def worst (l h : ℚ) (v : List (ℚ × ℚ)) : ℚ :=
  (v.map fun (d,t) => t * ⌊d/(if 0 ≤ t then l else h)⌋).sum

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

def model := lastWindow 8000000 le_rfl

def accept (l h : ℚ) : Bool :=
  decide (worst (l+trim) (h-trim) weightPairs ≤ (model.intervalExponent (l+trim) (h-trim):ℚ))

def check : ℚ → List ℚ → Bool
  | l, [] => decide (l=upper)
  | l, h::t => (decide (l ≤ h ∧ h ≤ upper) && accept l h) && check h t

private def piece (r : ℚ) : ℚ → List ℚ → Bool
  | l, [] => decide (l=r)
  | l, h::t => (decide (l ≤ h ∧ h ≤ upper) && accept l h) && piece r h t

private theorem link {r l : ℚ} {s t : List ℚ}
    (h : piece r l s = true) (ht : check r t = true) : check l (s ++ t) = true := by
  induction s generalizing l with
  | nil =>
    rw [piece, decide_eq_true_eq] at h
    subst l
    exact ht
  | cons x xs ih =>
    rw [piece, Bool.and_eq_true] at h
    rw [List.cons_append,check,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

private def p0 : List ℚ := [
  1079/215250, 107/21320, 22/4375, 83/16500, 19/3775, 277/55000, 31/6150, 107/21200,
  1079/213750, 11/2175, 107/21120, 19/3750, 1079/212500, 13/2560, 1079/212250, 107/21000,
  19/3725, 1079/211500, 107/20960, 107/20880, 1079/210000, 31/6025, 107/20720, 1079/208500,
  421/81000, 19/3650, 1079/207000, 277/53000]
private def proofData1 : PLift (piece (277/53000) (1/200) p0 = true) := ⟨by decide +kernel⟩
private theorem h0 : piece (277/53000) (1/200) p0 = true := proofData1.down

private def p1 : List ℚ := [
  1079/206250, 1277/244000, 759/145000, 11/2100, 107/20400, 31/5900, 83/15750, 107/20240,
  107/20200, 107/20160, 1079/202500, 2/375, 31/5800, 421/78750, 107/20000, 79/14750,
  1079/201000, 107/19840, 1079/199500, 13/2400, 19/3500, 1079/198750, 11/2025, 107/19680,
  31/5700, 1079/198000, 107/19600, 19/3475]
private def proofData2 : PLift (piece (19/3475) (277/53000) p1 = true) := ⟨by decide +kernel⟩
private theorem h1 : piece (19/3475) (277/53000) p1 = true := proofData2.down

private def p2 : List ℚ := [
  2/365, 421/76750, 1079/196500, 1079/195750, 83/15000, 19/3425, 1079/194250, 1079/193750,
  107/19200, 1079/193500, 6/1075, 31/5550, 19/3400, 1277/228000, 1079/192500, 107/19040,
  3/533, 11/1950, 277/49000, 107/18880, 19/3350, 1079/190000, 1079/189750, 107/18800,
  1079/189000, 107/18720, 107/18640, 1079/187500]
private def proofData3 : PLift (piece (1079/187500) (19/3475) p2 = true) := ⟨by decide +kernel⟩
private theorem h2 : piece (1079/187500) (19/3475) p2 = true := proofData3.down

private def p3 : List ℚ := [
  107/18560, 277/48000, 107/18480, 19/3275, 107/18400, 107/18320, 107/18240, 1079/183750,
  107/18160, 277/47000, 1079/183000, 31/5250, 1277/216000, 207/35000, 1079/182250, 3/506,
  19/3200, 107/18000, 421/70750, 31/5200, 19/3175, 1079/180000, 107/17800, 277/46000,
  107/17760, 19/3150, 1079/178500, 1079/177500]
private def proofData4 : PLift (piece (1079/177500) (1079/187500) p3 = true) := ⟨by decide +kernel⟩
private theorem h3 : piece (1079/177500) (1079/187500) p3 = true := proofData4.down

private def p4 : List ℚ := [
  1079/177000, 1079/176250, 107/17440, 107/17400, 1079/175000, 107/17280, 67/10800, 107/17200,
  1079/173250, 107/17160, 22/3525, 1/160, 1079/172500, 107/17040, 107/17000, 107/16960,
  1079/171000, 253/40000, 1079/170500, 107/16880, 1079/169500, 107/16800, 83/13000, 1079/168750,
  1079/168000, 107/16640, 19/2950, 277/43000]
private def proofData5 : PLift (piece (277/43000) (1079/177500) p4 = true) := ⟨by decide +kernel⟩
private theorem h4 : piece (277/43000) (1079/177500) p4 = true := proofData5.down

private def p5 : List ℚ := [
  1079/167250, 31/4800, 1079/166500, 107/16480, 22/3375, 1079/165000, 107/16320, 277/42000,
  19/2875, 83/12500, 1079/162000, 1/150, 107/16000, 3/448, 1079/160500, 31/4600,
  1079/160000, 107/15840, 1079/159500, 13/1920, 107/15800, 759/112000, 19/2800, 107/15760,
  2277/335000, 22/3225, 107/15680, 1079/157500]
private def proofData6 : PLift (piece (1079/157500) (277/43000) p5 = true) := ⟨by decide +kernel⟩
private theorem h5 : piece (1079/157500) (277/43000) p5 = true := proofData6.down

private def p6 : List ℚ := [
  107/15600, 1079/156750, 107/15520, 83/12000, 107/15400, 1079/155000, 1079/154750, 2277/326000,
  107/15280, 2277/325000, 1079/153750, 19/2700, 107/15200, 1079/153000, 107/15120, 19/2675,
  107/15040, 1079/151500, 107/15000, 22/3075, 44/6125, 107/14880, 1079/150000, 83/11500,
  723/100000, 1079/148500, 107/14720, 277/38000]
private def proofData7 : PLift (piece (277/38000) (1079/157500) p6 = true) := ⟨by decide +kernel⟩
private theorem h6 : piece (277/38000) (1079/157500) p6 = true := proofData7.down

private def p7 : List ℚ := [
  759/104000, 19/2600, 107/14600, 3/409, 1079/147000, 107/14560, 83/11250, 13/1760,
  1079/145500, 107/14400, 1079/145000, 19/2550, 107/14320, 1079/144000, 22/2925, 83/11000,
  107/14160, 31/4100, 1079/142500, 107/14080, 1079/141750, 107/14000, 107/13920, 1079/140000,
  107/13840, 107/13800, 421/54250, 1079/138750]
private def proofData8 : PLift (piece (1079/138750) (277/38000) p7 = true) := ⟨by decide +kernel⟩
private theorem h7 : piece (1079/138750) (277/38000) p7 = true := proofData8.down

private def p8 : List ℚ := [
  31/3975, 107/13680, 19/2425, 1079/137500, 579/73750, 107/13600, 83/10500, 277/35000,
  19/2400, 1277/161000, 31/3900, 207/26000, 1079/135000, 107/13360, 241/30000, 31/3850,
  19/2350, 107/13200, 11/1350, 1079/132000, 1079/131250, 107/13000, 107/12960, 19/2300,
  31/3750, 1079/130500, 83/10000, 19/2275]
private def proofData9 : PLift (piece (19/2275) (1079/138750) p8 = true) := ⟨by decide +kernel⟩
private theorem h8 : piece (19/2275) (1079/138750) p8 = true := proofData9.down

private def p9 : List ℚ := [
  1079/129000, 277/33000, 1079/128250, 67/7920, 1079/127500, 107/12600, 107/12560, 1079/126000,
  107/12480, 31/3600, 107/12400, 277/32000, 1079/123750, 107/12240, 107/12160, 19/2150,
  1079/121500, 107/12000, 19/2125, 1079/120000, 107/11840, 2/221, 1079/118750, 1079/118500,
  31/3400, 107/11680, 1079/117500, 107/11600]
private def proofData10 : PLift (piece (107/11600) (19/2275) p9 = true) := ⟨by decide +kernel⟩
private theorem h9 : piece (107/11600) (19/2275) p9 = true := proofData10.down

private def p10 : List ℚ := [
  1079/116250, 1277/137000, 1079/115500, 107/11440, 3/320, 19/2025, 107/11400, 2/213,
  1079/114750, 22/2325, 1079/114000, 83/8750, 107/11280, 759/80000, 19/2000, 277/29000,
  107/11200, 1079/112500, 241/25000, 1277/132000, 2277/235000, 1079/111250, 107/11000, 107/10960,
  3/307, 11/1125, 1079/110250, 107/10920]
private def proofData11 : PLift (piece (107/10920) (107/11600) p10 = true) := ⟨by decide +kernel⟩
private theorem h10 : piece (107/10920) (107/11600) p10 = true := proofData11.down

private def p11 : List ℚ := [
  1079/110000, 107/10880, 31/3150, 421/42750, 1079/109500, 19/1925, 277/28000, 99/10000,
  107/10800, 2277/229000, 1079/108000, 1/100, 44/4375, 22/2175, 107/10560, 1277/126000,
  1079/106250, 107/10480, 19/1850, 1079/105000, 107/10400, 2277/221000, 1079/104500, 31/3000,
  67/6480, 207/20000, 107/10320, 83/8000]
private def proofData12 : PLift (piece (83/8000) (107/10920) p11 = true) := ⟨by decide +kernel⟩
private theorem h11 : piece (83/8000) (107/10920) p11 = true := proofData12.down

private def p12 : List ℚ := [
  19/1825, 107/10240, 11/1050, 107/10200, 31/2950, 107/10160, 3/284, 2/189,
  107/10080, 1079/101250, 19/1775, 107/9920, 19/1750, 1079/99000, 107/9760, 107/9680,
  83/7500, 277/25000, 723/65000, 107/9600, 19/1700, 1079/96250, 11/975, 107/9400,
  1079/94500, 1079/93750, 277/24000, 13/1120]
private def proofData13 : PLift (piece (13/1120) (83/8000) p12 = true) := ⟨by decide +kernel⟩
private theorem h12 : piece (13/1120) (83/8000) p12 = true := proofData13.down

private def p13 : List ℚ := [
  107/9200, 3/257, 2/171, 22/1875, 83/7000, 107/9000, 107/8960, 1079/90000,
  19/1575, 2277/188000, 31/2550, 107/8800, 11/900, 2/163, 83/6750, 107/8640,
  107/8600, 1/80, 1079/86250, 11/875, 277/22000, 107/8480, 6/475, 31/2450,
  19/1500, 107/8400, 1079/84000, 107/8320]
private def proofData14 : PLift (piece (107/8320) (13/1120) p13 = true) := ⟨by decide +kernel⟩
private theorem h13 : piece (107/8320) (13/1120) p13 = true := proofData14.down

private def p14 : List ℚ := [
  19/1475, 31/2400, 107/8200, 1079/82500, 107/8160, 277/21000, 2277/172000, 83/6250,
  1079/81000, 1/75, 107/8000, 1079/80000, 1079/79500, 1079/78750, 83/6000, 107/7680,
  22/1575, 1079/77000, 19/1350, 107/7600, 31/2200, 1079/76500, 6/425, 2/141,
  31/2175, 1079/75000, 723/50000, 107/7360]
private def proofData15 : PLift (piece (107/7360) (107/8320) p14 = true) := ⟨by decide +kernel⟩
private theorem h14 : piece (107/7360) (107/8320) p14 = true := proofData15.down

private def p15 : List ℚ := [
  11/750, 107/7280, 107/7200, 83/5500, 107/7040, 1079/70000, 31/2000, 19/1225,
  421/27000, 2277/146000, 1079/69000, 1079/68750, 107/6800, 107/6760, 107/6720, 1079/67500,
  107/6640, 19/1175, 107/6600, 13/800, 277/17000, 107/6560, 1079/66000, 107/6480,
  1079/65250, 2277/137000, 107/6400, 1079/64500]
private def proofData16 : PLift (piece (1079/64500) (107/7360) p15 = true) := ⟨by decide +kernel⟩
private theorem h15 : piece (1079/64500) (107/7360) p15 = true := proofData16.down

private def p16 : List ℚ := [
  19/1125, 1079/63750, 1079/63000, 107/6240, 31/1800, 1079/62500, 19/1100, 277/16000,
  107/6160, 31/1775, 2277/130000, 107/6080, 3/170, 31/1750, 1277/72000, 1079/60750,
  107/6000, 1079/60000, 19/1050, 107/5840, 83/4500, 107/5760, 1079/57750, 3/160,
  31/1650, 1079/57000, 759/40000, 19/1000]
private def proofData17 : PLift (piece (19/1000) (1079/64500) p16 = true) := ⟨by decide +kernel⟩
private theorem h16 : piece (19/1000) (1079/64500) p16 = true := proofData17.down

private def p17 : List ℚ := [
  107/5600, 1079/56250, 107/5520, 1079/55500, 19/975, 22/1125, 1079/55000, 107/5440,
  1079/54750, 277/14000, 421/21250, 107/5400, 107/5360, 1079/54000, 1/50, 2/99,
  421/20750, 19/925, 1079/52500, 107/5200, 723/35000, 31/1500, 83/4000, 107/5120,
  19/900, 277/13000, 1079/50000, 83/3750]
private def proofData18 : PLift (piece (83/3750) (19/1000) p17 = true) := ⟨by decide +kernel⟩
private theorem h17 : piece (83/3750) (19/1000) p17 = true := proofData18.down

private def p18 : List ℚ := [
  107/4800, 22/975, 1079/47500, 2277/100000, 1079/47250, 19/825, 107/4640, 277/12000,
  1277/55000, 2277/98000, 107/4600, 67/2880, 421/18000, 2277/97000, 1079/45750, 421/17750,
  19/800, 31/1300, 107/4480, 1079/45000, 107/4400, 19/775, 1079/43750, 107/4320,
  22/875, 31/1225, 1079/42500, 2277/89000]
private def proofData19 : PLift (piece (2277/89000) (83/3750) p18 = true) := ⟨by decide +kernel⟩
private theorem h18 : piece (2277/89000) (83/3750) p18 = true := proofData19.down

private def p19 : List ℚ := [
  1079/42000, 107/4160, 31/1200, 1079/41250, 107/4080, 1079/40500, 2/75, 421/15750,
  107/4000, 13/480, 83/3000, 107/3840, 107/3800, 1079/38250, 1079/37500, 19/650,
  1079/36750, 31/1050, 107/3600, 3/100, 19/625, 1079/35000, 107/3440, 2277/73000,
  11/350, 19/600, 31/975, 107/3360]
private def proofData20 : PLift (piece (107/3360) (2277/89000) p19 = true) := ⟨by decide +kernel⟩
private theorem h19 : piece (107/3360) (2277/89000) p19 = true := proofData20.down

private def p20 : List ℚ := [
  1277/40000, 1079/33750, 2277/70000, 1079/33000, 19/575, 83/2500, 1/30, 107/3200,
  31/925, 1079/31500, 6/175, 107/3120, 31/900, 1079/31250, 579/16750, 277/8000,
  107/3040, 107/3000, 1079/30000, 19/525, 31/850, 2277/62000, 107/2880, 107/2800,
  1079/27000, 107/2600, 107/2560, 1079/25500]
private def proofData21 : PLift (piece (1079/25500) (107/3360) p20 = true) := ⟨by decide +kernel⟩
private theorem h20 : piece (1079/25500) (107/3360) p20 = true := proofData21.down

private def p21 : List ℚ := [
  107/2480, 421/9750, 1079/24750, 107/2400, 1079/24000, 2277/50000, 67/1440, 421/9000,
  759/16000, 19/400, 107/2240, 1079/22500, 107/2200, 11/225, 1079/22000, 107/2160,
  1079/21750, 1/20, 44/875, 19/375, 1277/25000, 1079/21000, 107/2080, 31/600,
  107/2000, 83/1500, 107/1920, 1079/18750]
private def proofData22 : PLift (piece (1079/18750) (1079/25500) p21 = true) := ⟨by decide +kernel⟩
private theorem h21 : piece (1079/18750) (1079/25500) p21 = true := proofData22.down

private def p22 : List ℚ := [
  107/1800, 2277/38000, 1079/18000, 3/50, 2/33, 107/1760, 1079/17500, 31/500,
  421/6750, 11/175, 19/300, 1277/20000, 1079/16500, 107/1600, 19/275, 1079/15000,
  723/10000, 421/5750, 11/150, 107/1440, 3/40, 759/10000, 107/1400, 31/400,
  1079/13750, 1079/13500, 83/1000, 107/1280]
private def proofData23 : PLift (piece (107/1280) (1079/18750) p22 = true) := ⟨by decide +kernel⟩
private theorem h22 : piece (107/1280) (1079/18750) p22 = true := proofData23.down

private def p23 : List ℚ := [
  19/225, 1079/12750, 193/2250, 1079/12500, 3/34, 421/4750, 107/1200, 1079/12000,
  277/3000, 759/8000, 19/200, 107/1120, 1079/11250, 99/1000, 1079/10500, 107/1040,
  31/300, 107/1000, 1079/10000, 19/175, 11/100, 83/750, 107/960, 421/3750,
  2277/20000, 1079/9000, 3/25, 1079/8750]
private def proofData24 : PLift (piece (1079/8750) (107/1280) p23 = true) := ⟨by decide +kernel⟩
private theorem h23 : piece (1079/8750) (107/1280) p23 = true := proofData24.down

private def p24 : List ℚ := [
  31/250, 22/175, 19/150, 421/3250, 1079/8250, 107/800, 1079/7500, 723/5000,
  11/75, 107/720, 19/125, 31/200, 1277/8000, 1079/6750, 83/500, 107/640,
  1079/6250, 3/17, 107/600, 1079/6000, 421/2250, 19/100, 107/560, 1079/5500,
  1079/5250, 107/520, 207/1000, 1079/5000]
private def proofData25 : PLift (piece (1079/5000) (1079/8750) p24 = true) := ⟨by decide +kernel⟩
private theorem h24 : piece (1079/5000) (1079/8750) p24 = true := proofData25.down

private def p25 : List ℚ := [
  11/50, 107/480, 2277/10000, 1079/4500, 19/75, 193/750, 107/400, 277/1000,
  1079/3750, 22/75, 31/100, 579/1750, 83/250, 107/320, 421/1250, 1079/3000,
  19/50, 1079/2750, 31/75, 1079/2500, 11/25, 2277/5000, 1079/2250, 107/200,
  421/750, 3/5, 31/50, 107/160]
private def proofData26 : PLift (piece (107/160) (1079/5000) p25 = true) := ⟨by decide +kernel⟩
private theorem h25 : piece (107/160) (1079/5000) p25 = true := proofData26.down

private def p26 : List ℚ := [
  1079/1500, 19/25, 1079/1250, 107/80, 1079/750, 3/2]
private def proofData27 : PLift (piece (3/2) (107/160) p26 = true) := ⟨by decide +kernel⟩
private theorem h26 : piece (3/2) (107/160) p26 = true := proofData27.down

def knots : List ℚ := lower :: (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ (p10 ++ (p11 ++ (p12 ++ (p13 ++ (p14 ++ (p15 ++ (p16 ++ (p17 ++ (p18 ++ (p19 ++ (p20 ++ (p21 ++ (p22 ++ (p23 ++ (p24 ++ (p25 ++ (p26)))))))))))))))))))))))))))

def endpoints : List ℚ := lower :: knots.drop 1

theorem checked : check lower (knots.drop 1) = true ∧ endpoints.length ≤ 6000 := by
  refine ⟨?_,by decide +kernel⟩
  change check lower (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ (p10 ++ (p11 ++ (p12 ++ (p13 ++ (p14 ++ (p15 ++ (p16 ++ (p17 ++ (p18 ++ (p19 ++ (p20 ++ (p21 ++ (p22 ++ (p23 ++ (p24 ++ (p25 ++ (p26))))))))))))))))))))))))))) = true
  apply link h0
  apply link h1
  apply link h2
  apply link h3
  apply link h4
  apply link h5
  apply link h6
  apply link h7
  apply link h8
  apply link h9
  apply link h10
  apply link h11
  apply link h12
  apply link h13
  apply link h14
  apply link h15
  apply link h16
  apply link h17
  apply link h18
  apply link h19
  apply link h20
  apply link h21
  apply link h22
  apply link h23
  apply link h24
  apply link h25
  have h := link h26 (show check (3/2) [] = true by decide +kernel)
  simpa using h
end Approximation.Divisors
end

section
/-! ## Certified bounds for logarithmic sums -/

namespace Approximation.Divisors
open LogSums Real

/-- Rounding a scaled logarithm reduces to the bit length of a power. -/
private theorem log2_pow_interval (n k : ℕ) (hn : 0 < n) :
    (((n^k : ℕ).log2 : ℕ) : ℝ) ≤ k * logb 2 n ∧
      k * logb 2 n < (((n^k : ℕ).log2 : ℕ) : ℝ) + 1 := by
  have h : 0 ≤ logb 2 ((n^k:ℕ):ℝ) := by
    apply logb_nonneg (by norm_num)
    exact Nat.one_le_cast.mpr (Nat.one_le_pow _ _ hn)
  have h₁ := Nat.floor_le h
  have h₂ := Nat.lt_floor_add_one (logb 2 ((n^k:ℕ):ℝ))
  have he : ⌊logb 2 ((n^k:ℕ):ℝ)⌋₊ = (n^k:ℕ).log2 := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast natFloor_logb_natCast 2 (n^k)
  rw [he, Nat.cast_pow, logb_pow] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The bit search uses inputs below 2^21. -/
private theorem power_bound {n k r : ℕ} (hb : n ≤ 1200000)
    (hk : k ≠ 0) (hr : 21*k ≤ r) : n^k < 2^r := by
  have he : n^k < ((2:ℕ)^21)^k :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hb (by decide : 1200000 < 2^21)) hk
  rw [← pow_mul] at he
  exact he.trans_le (Nat.pow_le_pow_right (by decide) hr)

def rBits (n : ℕ) : ℤ := (n^65536:ℕ).log2

theorem rBits_le (n : ℕ) (hn : 0 < n) :
    (rBits n:ℝ) ≤ 65536 * logb 2 n ∧ 65536 * logb 2 n < (rBits n:ℝ)+1 := by
  have h := log2_pow_interval n 65536 hn
  rw [Nat.cast_ofNat] at h
  simpa only [rBits, Int.cast_natCast] using h

def part (d t : ℚ) : ℚ :=
  let z := ((rBits d.num.toNat:ℚ) - rBits d.den)
  t*d*((z + if 0 ≤ t then -1 else 1) / 65536)

theorem part_le (d t : ℚ) (hd : 0 < d) :
    (part d t:ℝ) ≤ (t:ℝ)*d*logb 2 d := by
  have hn := Rat.num_pos.mpr hd
  have hp : 0 < d.num.toNat := by omega
  have hden := d.den_pos
  have he : (d:ℝ) = (d.num.toNat:ℝ) / d.den := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
    exact Rat.cast_def d
  have hb : logb 2 d = logb 2 (d.num.toNat) - logb 2 d.den := by
    conv_lhs => rw [he]
    exact logb_div (by positivity) (by positivity)
  obtain ⟨u,v⟩ := rBits_le _ hp
  obtain ⟨w,z⟩ := rBits_le _ hden
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold part
  dsimp only
  rw [hb]
  split
  · rename_i ht
    push_cast
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by exact_mod_cast ht) hd'.le)
    linarith
  · rename_i ht
    push_cast
    apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast (not_le.mp ht).le) hd'.le)
    linarith

def lb (l : List (ℚ × ℚ)) := (l.map fun (d,t) => part d t).sum

theorem lb_le (l : List (ℚ × ℚ)) (h : ∀ v ∈ l, 0 < v.1) :
    (lb l:ℝ) * log 2 ≤ mass l := by
  induction l with
  | nil => simp [lb,mass]
  | cons x l ih =>
    obtain ⟨d,t⟩ := x
    have hd : 0 < d := h (d,t) List.mem_cons_self
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hp := mul_le_mul_of_nonneg_right (part_le d t hd)
      (log_pos (by norm_num : (1:ℝ) < 2)).le
    rw [logb, mul_assoc, div_mul_cancel₀ _ (by linarith [log_two_gt_d9] : log 2 ≠ 0)] at hp
    simp only [lb,mass,List.map_cons,List.sum_cons,Rat.cast_add,add_mul] at hh ⊢
    exact add_le_add hp hh

end Approximation.Divisors
end

section
namespace MeshLog

open Real

def searchBits (n : ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | r+1 =>
    let m := lo + (1 <<< r)
    if (n >>> m) = 0 then searchBits n lo r else searchBits n m r

theorem searchBits_eq {n lo r : ℕ} (hn : n ≠ 0) (hl : lo ≤ n.log2)
    (hu : n.log2 < lo + 2^r) : searchBits n lo r = n.log2 := by
  induction r generalizing lo with
  | zero => rw [searchBits]; rw [pow_zero] at hu; omega
  | succ r ih =>
    rw [searchBits,Nat.one_shiftLeft]
    have hs (u : ℕ) : (n >>> u = 0) ↔ n < 2^u := by
      refine ⟨?_, Nat.shiftRight_eq_zero _ _⟩
      rw [Nat.shiftRight_eq_div_pow]
      exact fun h => lt_of_not_ge fun he => (Nat.div_pos he (by positivity)).ne' h
    simp only [hs]
    rw [pow_succ] at hu
    split
    next h =>
      exact ih hl ((Nat.log2_lt hn).mpr h)
    next h =>
      exact ih ((Nat.le_log2 hn).mpr (not_lt.mp h)) (by omega)

def fastBits (n : ℕ) : ℕ := searchBits (n^8192) 0 18

theorem fastBits_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 1200000) :
    fastBits n = (n^8192:ℕ).log2 := by
  have hz : n^8192 ≠ 0 := pow_ne_zero _ hn.ne'
  apply searchBits_eq hz (Nat.zero_le _)
  rw [Nat.zero_add,Nat.log2_lt hz]
  exact Approximation.Divisors.power_bound hb (by decide) (by decide)

def bits (n : ℕ) : ℤ :=
  if n ≤ 1200000 then fastBits n else (n^8192 : ℕ).log2

private theorem bits_eq (n : ℕ) (hn : 0 < n) :
    bits n = (((n^8192 : ℕ).log2 : ℕ):ℤ) := by
  unfold bits
  split
  next h => rw [fastBits_eq n hn h]
  next => rfl

def base (n : ℕ) : ℤ := (bits n - bits 200000 - 1) * 100000

def lo (n : ℕ) : ℤ := base n / 8192

def hi (n : ℕ) : ℤ := lo n + 26

private theorem bits_interval (n : ℕ) (hn : 0 < n) :
    (bits n:ℝ) ≤ 8192 * logb 2 n ∧ 8192 * logb 2 n < (bits n:ℝ)+1 := by
  have h := Approximation.Divisors.log2_pow_interval n 8192 hn
  rw [Nat.cast_ofNat] at h
  simpa only [bits_eq n hn, Int.cast_natCast] using h

theorem logInterval_all (n : ℕ) (hn : 0<n) :
    ((lo n:ℤ):ℝ)/100000 ≤ Real.logb 2 ((n:ℝ)/200000) ∧
    Real.logb 2 ((n:ℝ)/200000) ≤ ((hi n:ℤ):ℝ)/100000 := by
  obtain ⟨h₁,h₂⟩ := bits_interval n hn
  obtain ⟨h₃,h₄⟩ := bits_interval 200000 (by decide)
  rw [Nat.cast_ofNat] at h₃ h₄
  have hx : lo n * 8192 ≤ base n ∧ base n < (lo n + 1)*8192 := by
    unfold lo
    omega
  have h' : (lo n:ℝ)*8192 ≤ (base n:ℝ) ∧ (base n:ℝ) < ((lo n:ℝ)+1)*8192 := by
    exact_mod_cast hx
  have he : (base n:ℝ) = ((bits n:ℝ) - bits 200000 - 1)*100000 := by
    unfold base
    push_cast
    rfl
  rw [he] at h'
  rw [logb_div (by positivity) (by norm_num), hi, Int.cast_add,Int.cast_ofNat]
  constructor <;> linarith

theorem log_interval (n : ℕ) (hn : 0<n) (_hb : n≤1200000) :
    ((lo n:ℤ):ℝ)/100000 ≤ Real.logb 2 ((n:ℝ)/200000) ∧
    Real.logb 2 ((n:ℝ)/200000) ≤ ((hi n:ℤ):ℝ)/100000 :=
  logInterval_all n hn

end MeshLog
end

section
namespace Approximation.Divisors

open LogSums Real

private def searchRBits (n : ℕ) : ℤ :=
  if 0 < n ∧ n ≤ 1200000 then MeshLog.searchBits (n^65536) 0 21 else rBits n

private theorem searchRBits_eq (n : ℕ) : searchRBits n = rBits n := by
  unfold searchRBits
  split
  next h =>
    have hz : n^65536 ≠ 0 := pow_ne_zero _ h.1.ne'
    unfold rBits
    congr 1
    apply MeshLog.searchBits_eq hz (Nat.zero_le _)
    rw [Nat.zero_add,Nat.log2_lt hz]
    exact Approximation.Divisors.power_bound h.2 (by decide) (by decide)
  next => rfl

def kernelLb (l : List (ℚ × ℚ)) : ℚ :=
  (l.map fun (d,t) =>
    let z := ((searchRBits d.num.toNat:ℚ) - searchRBits d.den)
    t*d*((z + if 0 ≤ t then -1 else 1) / 65536)).sum

theorem kernelLb_eq (l : List (ℚ × ℚ)) : kernelLb l = lb l := by
  simp only [kernelLb,lb,part,searchRBits_eq]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem numbers_kernel : (∀ s ∈ weightPairs, (1:ℚ)/201 ≤ s.1 ∧ s.1 ≤ 3/2) ∧
    balance weightPairs = 0 ∧ LogSums.norm weightPairs ≤ 53 ∧ loss weightPairs ≤ 25 ∧ 0.6161 ≤ lb weightPairs := by
  rw [← kernelLb_eq]
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem mass_ok_kernel : 0.427 ≤ mass weightPairs := by
  have h : (0.6161:ℝ) ≤ lb weightPairs := by simpa using Rat.cast_mono (K:=ℝ) numbers_kernel.2.2.2.2
  have g := log_two_gt_d9
  have hh := mul_le_mul_of_nonneg_right h (le_of_lt (log_pos (by norm_num : (1:ℝ)<2)))
  exact le_trans (by linarith : 0.427 ≤ (lb weightPairs:ℝ) * log 2)
    (lb_le weightPairs (fun v h => lt_of_lt_of_le (by norm_num) (numbers_kernel.1 v h).1))

end Approximation.Divisors
end

end BBM.Squares

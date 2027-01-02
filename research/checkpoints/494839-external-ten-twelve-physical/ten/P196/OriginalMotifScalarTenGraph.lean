import P196.Foundations.LychrelDigitSums
/-! SOURCE_ONLY_UNCOMPILED. Exact ten-clock forward graph closure for the
34 growth-last rotation representatives with 3 or 4 growth clocks.
Cell recurrence adapted from the independent eight-clock draft.
The physical interface remains a separate obligation. -/
namespace P196.OriginalMotifScalarTenGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def digits : List Nat := [0,1,2,3,4,5,6,7,8,9]
private def bits : List Nat := [0,1]
private def bit (v t : Nat) : Nat := v/2^t%2
private def growthBefore (g : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => growthBefore g t+bit g t

private def base (g : Nat) : Nat := 10^(growthBefore g 10)
private def encode (g l h d : Nat) : Nat := (l*1024+h)*base g+d

/-- Each forward temporal column has a bounded low output, a raw high
output and binary low/high carries. On growth the next physical high
digit is the stored previous-column output, not this raw output. -/
private def forwardScan (g l h d a0 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | 0,_,a,_,ll,hh,nd =>
    if a=a0 then [encode g ll hh nd] else []
  | fuel+1,t,a,b,ll,hh,nd =>
    let q := a+b
    let low := q+bit l t
    bits.flatMap fun j =>
      let high := q+j
      if high/10=bit h t then
        let grown := bit g t=1
        let w := 10^(growthBefore g t)
        let delay := d/w%10
        forwardScan g l h d a0 fuel (t+1) (low%10)
          (if grown then delay else high%10)
          (ll+(low/10)*2^t) (hh+j*2^t)
          (nd+(if grown then (high%10)*w else 0))
      else []

def tenForward (g s : Nat) : List Nat :=
  let d := s%base g
  let v := s/base g
  let l := v/1024
  let h := v%1024
  digits.flatMap fun a =>
    forwardScan g l h d a 10 0 a
      (d/10^(growthBefore g 10-1)%10) 0 0 0

structure TenCase where
  mask : Nat
  initial : Nat
  terminalThree : Nat
  terminalSix : Nat
  certificate : List Nat
  deriving DecidableEq

def tenCases : List TenCase := [
  ⟨515,515111,699050336,349525663,[515111]⟩,
  ⟨517,517111,699050366,349525633,[517111]⟩,
  ⟨518,518111,699050363,349525636,[518111]⟩,
  ⟨519,5191111,6990503636,3495256363,[5191111]⟩,
  ⟨521,521111,699050336,349525663,[521111]⟩,
  ⟨522,522111,699050333,349525666,[522111]⟩,
  ⟨523,5231111,6990503336,3495256663,[5231111]⟩,
  ⟨524,524111,699050336,349525663,[524111]⟩,
  ⟨525,5251111,6990503366,3495256633,[5251111]⟩,
  ⟨526,5261111,6990503363,3495256636,[5261111]⟩,
  ⟨529,529111,699050366,349525633,[529111]⟩,
  ⟨530,530111,699050363,349525636,[530111]⟩,
  ⟨531,5311111,6990503636,3495256363,[5311111]⟩,
  ⟨532,532111,699050366,349525633,[532111]⟩,
  ⟨533,5331111,6990503666,3495256333,[5331111]⟩,
  ⟨534,5341111,6990503663,3495256336,[5341111]⟩,
  ⟨536,536111,699050363,349525636,[536111]⟩,
  ⟨537,5371111,6990503636,3495256363,[5371111]⟩,
  ⟨538,5381111,6990503633,3495256366,[5381111]⟩,
  ⟨540,5401111,6990503636,3495256363,[5401111]⟩,
  ⟨546,546111,699050333,349525666,[546111,559304400,559816500,559336410,559848510,559306401,559818501,559338411,559850511]⟩,
  ⟨547,5471111,6990503336,3495256663,[5471111,5592578100,5597699100,5592898200,5598019200,5592598110,5597719110,5592918210,5598039210,1571487366,1576608366,1571807466,1576928466,1571507376,1576628376,1571827476,1576948476,1571497367,1576618367,1571817467,1576938467,1571517377,1576638377,1571837477,1576958477,1566728477,1571849477,1567048577,1572169577,1566748487,1571869487,1567068587,1572189587,1566738478,1571859478,1567058578,1572179578,1566758488,1571879488,1567078588,1572199588,6812327577,6817448577,6812647677,6817768677,6812347587,6817468587,6812667687,6817788687,6812337578,6817458578,6812657678,6817778678,6812357588,6817478588,6812677688,6817798688,7138648488,7143769488,7138968588,7144089588,7138668498,7143789498,7138988598,7144109598,7138658489,7143779489,7138978589,7144099589,7138678499,7143799499,7138998599,7144119599]⟩,
  ⟨548,548111,699050336,349525663,[548111,561547101,562059201,561579111,562091211,561551102,562063202,561583112,562095212]⟩,
  ⟨549,5491111,6990503366,3495256633,[5491111]⟩,
  ⟨550,5501111,6990503363,3495256636,[5501111]⟩,
  ⟨553,5531111,6990503336,3495256663,[5531111]⟩,
  ⟨554,5541111,6990503333,3495256666,[5541111,5675687146,5680808146,5676007246,5681128246,5675767156,5680888156,5676087256,5681208256,5675707147,5680828147,5676027247,5681148247,5675787157,5680908157,5676107257,5681228257]⟩,
  ⟨556,5561111,6990503336,3495256663,[5561111]⟩,
  ⟨561,5611111,6990503366,3495256633,[5611111,345840000,346160100,345850001,346170101,8112723333,8117844333,8113043433,8118164433,8112883343,8118004343,8113203443,8118324443,8112733334,8117854334,8113053434,8118174434,8112893344,8118014344,8113213444,8118334444,8449325050,8454446050,8449645150,8454766150,8449485060,8454606060,8449805160,8454926160,8449335051,8454456051,8449655151,8454776151,8449495061,8454616061,8449815161,8454936161,6758409595,6758729695,6758419596,6758739696,6845480596,6845800696,6845490597,6845810697,9381289605,9381609705,9381299606,9381619706,9468360606,9468680706,9468370607,9468690707,8398789255,8399109355,8398949265,8399269365,8398799256,8399119356,8398959266,8399279366,7091200476,7091520576,7091360486,7091680586,9714000586,9714320686,9714160596,9714480696,7091210477,7091530577,7091370487,7091690587,9714010587,9714330687,9714170597,9714490697,6811585592,6816706592,6811905692,6817026692,6811595593,6816716593,6811915693,6817036693,1691587373,1696708373,1691907473,1697028473,1691747383,1696868383,1692067483,1697188483,1691597374,1696718374,1691917474,1697038474,1691757384,1696878384,1692077484,1697198484,6937106483,6942227483,6937426583,6942547583,6937266493,6942387493,6937586593,6942707593,6937116484,6942237484,6937436584,6942557584,6937276494,6942397494,6937596594,6942717594,6768807604,6773928604,6769127704,6774248704,6768817605,6773938605,6769137705,6774258705,6853328605,6858449605,6853648705,6858769705,6853338606,6858459606,6853658706,6858779706,1858068364,1863189364,1858388464,1863509464,1858228374,1863349374,1858548474,1863669474,1858078365,1863199365,1858398465,1863519465,1858238375,1863359375,1858558475,1863679475,7098968585,7104089585,7099288685,7104409685,7099128595,7104249595,7099448695,7104569695,7098978586,7104099586,7099298686,7104419686,7099138596,7104259596,7099458696,7104579696,7927749609,7928069709,7927909619,7928229719,8091839600,8092159700,2213820996,2218941996,2213830997,2218951997,7464700096,7464710097]⟩,
  ⟨562,5621111,6990503363,3495256636,[5621111,5593214001,5598335001,5593534101,5598655101,5593234002,5598355002,5593554102,5598675102]⟩,
  ⟨564,5641111,6990503366,3495256633,[5641111,5612422003,5617543003,5612742103,5617863103,5612462004,5617583004,5612782104,5617903104]⟩,
  ⟨585,5851111,6990503636,3495256363,[5851111]⟩,
  ⟨586,5861111,6990503633,3495256366,[5861111,6000976325,6006097325,6001616425,6006737425,6001056335,6006177335,6001696435,6006817435,6000996326,6006117326,6001636426,6006757426,6001076336,6006197336,6001716436,6006837436,6318442930,6323563930,6318522940,6323643940,6318462931,6323583931,6318542941,6323663941,5683256019,5688377019,5683896119,5689017119,5683336029,5688457029,5683976129,5689097129,6012016009,6017137009,6012096019,6017217019,6339596030,6344717030,6339676040,6344797040,5953451100,5958572100,5954091200,5959212200,5953531110,5958652110,5954171210,5959292210,5953471101,5958592101,5954111201,5959232201,5953551111,5958672111,5954191211,5959312211,788934004,794055004,789574104,794695104,788954005,794075005,789594105,794715105,772287009,777408009,772927109,778048109,6034533204,6039654204,6035173304,6040294304,6034553205,6039674205,6035193305,6040314305]⟩,
  ⟨594,5941111,6990503663,3495256336,[5941111,6086525252,6091646252,6087165352,6092286352,6086685262,6091806262,6087325362,6092446362,6086545253,6091666253,6087185353,6092306353,6086705263,6091826263,6087345363,6092466363]⟩]

private theorem forward_initial :
    ∀ c∈tenCases, c.initial∈c.certificate := by decide

private theorem forward_closed :
    ∀ c∈tenCases, ∀ s∈c.certificate,
      ∀ v∈tenForward c.mask s, v∈c.certificate := by decide

private theorem forward_targets :
    ∀ c∈tenCases,
      c.terminalThree∉c.certificate ∧ c.terminalSix∉c.certificate := by decide

/-- The exact forward graph cannot reach either homogeneous-middle
terminal, at ANY spatial length. The input is a graph path, not an
assumed numerical cap cycle. -/
theorem ten_forward_graph_obstruction (c : TenCase)
    (hc : c∈tenCases) (s : Nat → Nat) (n : Nat)
    (h0 : s 0=c.initial)
    (h : ∀ i, i<n → s (i+1)∈tenForward c.mask (s i)) :
    s n≠c.terminalThree ∧ s n≠c.terminalSix := by
  have hr : ∀ i, i≤n → s i∈c.certificate := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h0]
      exact forward_initial c hc
    | succ i ih =>
      intro hi
      exact forward_closed c hc (s i) (ih (by omega))
        (s (i+1)) (h i (by omega))
  have ht := forward_targets c hc
  constructor
  · intro he
    exact ht.1 (he ▸ hr n (Nat.le_refl _))
  · intro he
    exact ht.2 (he ▸ hr n (Nat.le_refl _))

#print axioms ten_forward_graph_obstruction

def graphSlots (g : Nat) (t : Nat) : Nat := growthBefore g t

def graphBase (g : Nat) : Nat := base g

def graphMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => graphMask f t+f t*2^t

def graphDelay (g : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => graphDelay g f t+
      (if g/2^t%2=1 then f t*10^(graphSlots g t) else 0)

def graphPort (g : Nat) (l h d : Nat → Nat) : Nat :=
  (graphMask l 10*1024+graphMask h 10)*graphBase g+graphDelay g d 10

/-- Every exact temporal forward witness is accepted by the literal
existing forward scan. The final low digit closes the temporal seam,
and the first high digit comes from the last growth slot. -/
theorem ten_forward_of_decoded_cells
    (g s : Nat) (a b ln hn : Nat → Nat)
    (ha : a 0<10) (hret : a 10=a 0)
    (hb0 : b 0=(s%graphBase g)/10^(graphSlots g 10-1)%10)
    (hhn : ∀ t, t<10 → hn t≤1)
    (hl : ∀ t, t<10 →
      ln t=(a t+b t+(s/graphBase g/1024)/2^t%2)/10)
    (hh : ∀ t, t<10 →
      (a t+b t+hn t)/10=(s/graphBase g%1024)/2^t%2)
    (ha' : ∀ t, t<10 →
      a (t+1)=(a t+b t+(s/graphBase g/1024)/2^t%2)%10)
    (hb' : ∀ t, t<10 →
      b (t+1)=(if g/2^t%2=1 then
        (s%graphBase g)/10^(graphSlots g t)%10
        else (a t+b t+hn t)%10)) :
    graphPort g ln hn (fun t => (a t+b t+hn t)%10)∈tenForward g s := by
  let l := s/base g/1024
  let h := s/base g%1024
  let d := s%base g
  let raw := fun t => (a t+b t+hn t)%10
  have go : ∀ fuel t, t+fuel=10 →
      graphPort g ln hn raw∈
        forwardScan g l h d (a 0) fuel t (a t) (b t)
          (graphMask ln t) (graphMask hn t) (graphDelay g raw t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro t ht
      have he : t=10 := by omega
      subst t
      simp [forwardScan,hret,graphPort,graphBase,encode]
    | succ fuel ih =>
      intro t ht
      have ht10 : t<10 := by omega
      have hj : hn t∈bits := by simp [bits] <;> omega
      have highEq : (a t+b t+hn t)/10=bit h t := hh t ht10
      have next := ih (t+1) (by omega)
      simp only [forwardScan,List.mem_flatMap]
      refine ⟨hn t,hj,?_⟩
      rw [if_pos highEq]
      have ea : a (t+1)=(a t+b t+bit l t)%10 := ha' t ht10
      have eb : b (t+1)=(if bit g t=1 then
          d/10^(growthBefore g t)%10 else raw t) := hb' t ht10
      have el : ln t=(a t+b t+bit l t)/10 := hl t ht10
      simpa only [graphMask,graphDelay,graphSlots,bit,raw,ea,eb,el] using next
  have hdigit : a 0∈digits := by simp [digits] <;> omega
  unfold tenForward
  simp only [List.mem_flatMap]
  refine ⟨a 0,hdigit,?_⟩
  have z := go 10 0 (by decide)
  simpa only [l,h,d,graphMask,graphDelay,graphBase,graphSlots,hb0] using z

#print axioms ten_forward_of_decoded_cells
end P196.OriginalMotifScalarTenGraph

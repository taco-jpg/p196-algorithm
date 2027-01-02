import P196.Foundations.LychrelDigitSums
/-! SOURCE_ONLY_UNCOMPILED. Twelve-clock abstract spatial graph.
The existing six-clock modular budget restricts legal returns to
three growth clocks; the 19 growth-last rotation representatives
split into 18 dead forward initials and the spaced-four mask 2184.
Its inverse graph has a complete 854-state certificate. The exact
physical membership for these graphs remains an additional obligation.
No bounded cap-width assumption or kernel claim. -/
namespace P196.OriginalMotifScalarTwelveGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def digits : List Nat := [0,1,2,3,4,5,6,7,8,9]
private def bits : List Nat := [0,1]
private def bit (v t : Nat) : Nat := v/2^t%2
private def growthBefore (g : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => growthBefore g t+bit g t

private def base (g : Nat) : Nat := 10^(growthBefore g 12)
private def encode (g l h d : Nat) : Nat := (l*4096+h)*base g+d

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

def twelveForward (g s : Nat) : List Nat :=
  let d := s%base g
  let v := s/base g
  let l := v/4096
  let h := v%4096
  digits.flatMap fun a =>
    forwardScan g l h d a 12 0 a
      (d/10^(growthBefore g 12-1)%10) 0 0 0

/-- Inverse column scan for the spacedFour calendar. Recover the
untruncated raw sum from a proposed low incoming bit; a growth edge
uses the NEXT stored high output but records its PREVIOUS delayed
digit from the actual high input of the following temporal phase. -/
private def backwardScan (ll hh d a0 b0 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | 0,_,a,b,l,h,nd =>
    if a=a0 ∧ b=b0 then [encode 2184 l h nd] else []
  | fuel+1,t,ao,bo,l,h,nd =>
    let grown := t%4=3
    let w := 10^(t/4)
    let raw := if grown then d/w%10 else bo
    let total := ao+10*bit ll t
    bits.flatMap fun j =>
      if j≤total then
        let q := total-j
        let high := q+bit hh t
        if q≤18 ∧ high%10=raw then
          digits.flatMap fun a =>
            if a≤q ∧ q-a<10 then
              backwardScan ll hh d a0 b0 fuel (t-1) a (q-a)
                (l+j*2^t) (h+(high/10)*2^t)
                (nd+(if grown then bo*w else 0))
            else []
        else []
      else []

def twelveBackward (s : Nat) : List Nat :=
  let d := s%1000
  let v := s/1000
  digits.flatMap fun a =>
    digits.flatMap fun b =>
      backwardScan (v/4096) (v%4096) d a b 12 11 a b 0 0 0

structure TwelveCase where
  mask : Nat
  initial : Nat
  terminalThree : Nat
  terminalSix : Nat
  certificate : List Nat
  deriving DecidableEq

def twelveCases : List TwelveCase := [
  ⟨2051,2051111,11184810336,5592405663,[2051111]⟩,
  ⟨2053,2053111,11184810366,5592405633,[2053111]⟩,
  ⟨2054,2054111,11184810363,5592405636,[2054111]⟩,
  ⟨2057,2057111,11184810336,5592405663,[2057111]⟩,
  ⟨2058,2058111,11184810333,5592405666,[2058111]⟩,
  ⟨2060,2060111,11184810336,5592405663,[2060111]⟩,
  ⟨2065,2065111,11184810366,5592405633,[2065111]⟩,
  ⟨2066,2066111,11184810363,5592405636,[2066111]⟩,
  ⟨2068,2068111,11184810366,5592405633,[2068111]⟩,
  ⟨2072,2072111,11184810363,5592405636,[2072111]⟩,
  ⟨2081,2081111,11184810336,5592405663,[2081111]⟩,
  ⟨2082,2082111,11184810333,5592405666,[2082111]⟩,
  ⟨2084,2084111,11184810336,5592405663,[2084111]⟩,
  ⟨2088,2088111,11184810333,5592405666,[2088111]⟩,
  ⟨2096,2096111,11184810336,5592405663,[2096111]⟩,
  ⟨2114,2114111,11184810363,5592405636,[2114111]⟩,
  ⟨2116,2116111,11184810366,5592405633,[2116111]⟩,
  ⟨2120,2120111,11184810363,5592405636,[2120111]⟩]

def spacedFourBackwardCertificate : List Nat := [11184810333,5592405666,2239146444,2271914443,2763434434,2796202433,10627754344,10660522343,11152042334,5625173665,6116693656,6149461655,13981013566,14013781565,14505301556,14538069555,4473378222,4506146221,4997666212,5030434211,12861986122,12894754121,13386274112,13419042111,4465194323,4497962322,4989482313,5022250312,12853802223,12886570222,13378090213,13410858212,4342434233,4375202232,4866722223,4899490222,12731042133,12763810132,13255330123,13288098122,4334250334,4367018333,4858538324,4891306323,12722858234,12755626233,13247146224,13279914223,2378274332,2411042331,2902562322,2935330321,10766882232,10799650231,11291170222,11323938221,2370090433,2402858432,2894378423,2927146422,10758698333,10791466332,11282986323,11315754322,2247330343,2280098342,2771618333,2804386332,10635938243,10668706242,11160226233,11192994232,5584221767,5616989766,6108509757,6141277756,13972829667,14005597666,14497117657,14529885656,5461461677,5494229676,5985749667,6018517666,13850069577,13882837576,14374357567,14407125566,5453277778,5486045777,5977565768,6010333767,13841885678,13874653677,14366173668,14398941667,3497301776,3530069775,4021589766,4054357765,11885909676,11918677675,12410197666,12442965665,3489117877,3521885876,4013405867,4046173866,11877725777,11910493776,12402013767,12434781766,3366357787,3399125786,3890645777,3923413776,11754965687,11787733686,12279253677,12312021676,3358173888,3390941887,3882461878,3915229877,11746781788,11779549787,12271069778,12303837777,1119300000,1135692101,1168460100,9524300001,9557068000,1381572011,1414340010,1905860001,1938628000,1397964112,1430732111,1922252102,1955020101,9786572012,9819340011,10310860002,10343628001,5315652110,5839940100,13704260010,14228548000,5332044211,5364812210,5856332201,5889100200,13720652111,13753420110,14244940101,14277708100,5577924121,5610692120,6102212111,6134980110,13966532021,13999300020,14490820011,14523588010,5594316222,5627084221,6118604212,6151372211,13982924122,14015692121,14507212112,14539980111,5309506200,13698114100,5325898301,5358666300,13714506201,13747274200,5571778211,5604546210,6096066201,6128834200,13960386111,13993154110,14484674101,14517442100,5588170312,5620938311,6112458302,6145226301,13976778212,14009546211,14501066202,14533834201,3214402310,3738690300,11603010210,12127298200,3230794411,3263562410,3755082401,3787850400,11619402311,11652170310,12143690301,12176458300,3476674321,3509442320,4000962311,4033730310,11865282221,11898050220,12389570211,12422338210,3493066422,3525834421,4017354412,4050122411,11881674322,11914442321,12405962312,12438730311,1070116002,1102884001,1061932103,1094700102,9450540003,9483308002,1332388013,1365156012,1856676003,1889444002,1324204114,1356972113,1848492104,1881260103,9712812014,9745580013,10237100004,10269868003,5266468112,5299236111,5790756102,5823524101,13655076012,13687844011,14179364002,14212132001,5258284213,5291052212,5782572203,5815340202,13646892113,13679660112,14171180103,14203948102,5528740123,5561508122,6053028113,6085796112,13917348023,13950116022,14441636013,14474404012,5520556224,5553324223,6044844214,6077612213,13909164124,13941932123,14433452114,14466220113,5260322202,5293090201,13648930102,13681698101,5252138303,5284906302,13640746203,13673514202,5522594213,5555362212,6046882203,6079650202,13911202113,13943970112,14435490103,14468258102,5514410314,5547178313,6038698304,6071466303,13903018214,13935786213,14427306204,14460074203,3165218312,3197986311,3689506302,3722274301,11553826212,11586594211,12078114202,12110882201,3157034413,3189802412,3681322403,3714090402,11545642313,11578410312,12069930303,12102698302,3427490323,3460258322,3951778313,3984546312,11816098223,11848866222,12340386213,12373154212,3419306424,3452074423,3943594414,3976362413,11807914324,11840682323,12332202314,12364970313,332356020,856644010,348748121,381516120,873036111,905804110,8737356021,8770124020,9261644011,9294412010,201412031,234180030,725700021,758468020,217804132,250572131,742092122,774860121,8606412032,8639180031,9130700022,9163468021,4528708130,5052996120,12917316030,13441604020,4545100231,4577868230,5069388221,5102156220,12933708131,12966476130,13457996121,13490764120,4397764141,4430532140,4922052131,4954820130,12786372041,12819140040,13310660031,13343428030,4414156242,4446924241,4938444232,4971212231,12802764142,12835532141,13327052132,13359820131,4522562220,5046850210,12911170120,13435458110,4538954321,4571722320,5063242311,5096010310,12927562221,12960330220,13451850211,13484618210,4391618231,4424386230,4915906221,4948674220,12780226131,12812994130,13304514121,13337282120,4408010332,4440778331,4932298322,4965066321,12796618232,12829386231,13320906222,13353674221,2427458330,2951746320,10816066230,11340354220,2443850431,2476618430,2968138421,3000906420,10832458331,10865226330,11356746321,11389514320,2296514341,2329282340,2820802331,2853570330,10685122241,10717890240,11209410231,11242178230,2312906442,2345674441,2837194432,2869962431,10701514342,10734282341,11225802332,11258570331,283172022,315940021,807460012,840228011,274988123,307756122,799276113,832044112,8663596023,8696364022,9187884013,9220652012,152228033,184996032,676516023,709284022,144044134,176812133,668332124,701100123,8532652034,8565420033,9056940024,9089708023,4479524132,4512292131,5003812122,5036580121,12868132032,12900900031,13392420022,13425188021,4471340233,4504108232,4995628223,5028396222,12859948133,12892716132,13384236123,13417004122,4348580143,4381348142,4872868133,4905636132,12737188043,12769956042,13261476033,13294244032,4340396244,4373164243,4864684234,4897452233,12729004144,12761772143,13253292134,13286060133,3491155866,3523923865,4015443856,4048211855,11879763766,11912531765,12404051756,12436819755,3482971967,3515739966,4007259957,4040027956,11871579867,11904347866,12395867857,12428635856,3360211877,3392979876,3884499867,3917267866,11748819777,11781587776,12273107767,12305875766,3352027978,3384795977,3876315968,3909083967,11740635878,11773403877,12264923868,12297691867,7687507976,7720275975,8211795966,8244563965,16076115876,16108883875,16600403866,16633171865,16067931977,16100699976,16592219967,16624987966,7556563987,7589331986,8080851977,8113619976,15945171887,15977939886,16469459877,16502227876,15936987988,15969755987,16461275978,16494043977,5518645668,5551413667,6042933658,6075701657,13907253568,13940021567,14431541558,14464309557,5535037769,5567805768,6059325759,6092093758,13923645669,13956413668,14447933659,14480701658,5387701679,5420469678,5911989669,5944757668,13776309579,13809077578,14300597569,14333365568,5436861779,5961149769,13825469679,14349757669,3423541778,3456309777,3947829768,3980597767,11812149678,11844917677,12336437668,12369205667,3439933879,3472701878,3964221869,3996989868,11828541779,11861309778,12352829769,12385597768,3292597789,3325365788,3816885779,3849653778,11681205689,11713973688,12205493679,12238261678,3341757889,3866045879,11730365789,12254653779,3417395868,3450163867,3941683858,3974451857,11806003768,11838771767,12330291758,12363059757,3433787969,3466555968,3958075959,3990843958,11822395869,11855163868,12346683859,12379451858,3286451879,3319219878,3810739869,3843507868,11675059779,11707827778,12199347769,12232115768,3335611979,3859899969,11724219879,12248507869,7613747978,7646515977,8138035968,8170803967,16002355878,16035123877,16526643868,16559411867,16018747979,16051515978,16543035969,16575803968,7482803989,7515571988,8007091979,8039859978,15871411889,15904179888,16395699879,16428467878,15920571989,16444859979,4412245686,4445013685,4936533676,4969301675,12800853586,12833621585,13325141576,13357909575,4404061787,4436829786,4928349777,4961117776,12792669687,12825437686,13316957677,13349725676,4674517697,4707285696,5198805687,5231573686,13063125597,13095893596,13587413587,13620181586,4666333798,4699101797,5190621788,5223389787,13054941698,13087709697,13579229688,13611997687,2317141796,2349909795,2841429786,2874197785,10705749696,10738517695,11230037686,11262805685,2308957897,2341725896,2833245887,2866013886,10697565797,10730333796,11221853787,11254621786,3103701797,3136469796,11492309697,11525077696,3095517898,3128285897,11484125798,11516893797,2310995886,2343763885,2835283876,2868051875,10699603786,10732371785,11223891776,11256659775,2302811987,2335579986,2827099977,2859867976,10691419887,10724187886,11215707877,11248475876,2573267897,2606035896,3097555887,3130323886,10961875797,10994643796,11486163787,11518931786,2565083998,2597851997,3089371988,3122139987,10953691898,10986459897,11477979888,11510747887,6507347996,6540115995,7031635986,7064403985,14895955896,14928723895,15420243886,15453011885,14887771997,14920539996,15412059987,15444827986,7293907997,7326675996,15682515897,15715283896,15674331998,15707099997,4338485688,4371253687,4862773678,4895541677,12727093588,12759861587,13251381578,13284149577,4354877789,4387645788,4879165779,4911933778,12743485689,12776253688,13267773679,13300541678,4600757699,4633525698,5125045689,5157813688,12989365599,13022133598,13513653589,13546421588,4649917799,5174205789,13038525699,13562813689,2243381798,2276149797,2767669788,2800437787,10631989698,10664757697,11156277688,11189045687,2259773899,2292541898,2784061889,2816829888,10648381799,10681149798,11172669789,11205437788,3029941799,3062709798,11418549699,11451317698,3079101899,11467709799,2237235888,2270003887,2761523878,2794291877,10625843788,10658611787,11150131778,11182899777,2253627989,2286395988,2777915979,2810683978,10642235889,10675003888,11166523879,11199291878,2499507899,2532275898,3023795889,3056563888,10888115799,10920883798,11412403789,11445171788,2548667999,3072955989,10937275899,11461563889,6433587998,6466355997,6957875988,6990643987,14822195898,14854963897,15346483888,15379251887,14838587999,14871355998,15362875989,15395643988,7220147999,7252915998,15608755899,15641523898,15657915999]

private theorem forward_initial :
    ∀ c∈twelveCases, c.initial∈c.certificate := by decide

private theorem forward_closed :
    ∀ c∈twelveCases, ∀ s∈c.certificate,
      ∀ v∈twelveForward c.mask s, v∈c.certificate := by decide

private theorem forward_targets :
    ∀ c∈twelveCases,
      c.terminalThree∉c.certificate ∧ c.terminalSix∉c.certificate := by decide

private theorem backward_closed :
    ∀ s∈spacedFourBackwardCertificate,
      ∀ v∈twelveBackward s, v∈spacedFourBackwardCertificate := by decide

private theorem backward_endpoints :
    11184810333∈spacedFourBackwardCertificate ∧
      5592405666∈spacedFourBackwardCertificate ∧
      2184111∉spacedFourBackwardCertificate := by decide

/-- The exact forward graph cannot reach either homogeneous-middle
terminal, at ANY spatial length. The input is a graph path, not an
assumed numerical cap cycle. -/
theorem twelve_forward_graph_obstruction (c : TwelveCase)
    (hc : c∈twelveCases) (s : Nat → Nat) (n : Nat)
    (h0 : s 0=c.initial)
    (h : ∀ i, i<n → s (i+1)∈twelveForward c.mask (s i)) :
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

/-- The reverse graph of the spacedFour calendar excludes its
physical initial state, without enumerating the enormous forward cone. -/
theorem twelve_spacedFour_graph_obstruction (s : Nat → Nat) (n : Nat)
    (h0 : s 0=2184111)
    (h : ∀ i, i<n → s i∈twelveBackward (s (i+1))) :
    s n≠11184810333 ∧ s n≠5592405666 := by
  have exclude (ht : s n∈spacedFourBackwardCertificate) : False := by
    have hr : ∀ k, k≤n → s (n-k)∈spacedFourBackwardCertificate := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa only [Nat.sub_zero] using ht
      | succ k ih =>
        intro hk
        have ha : n-(k+1)<n := by omega
        have hb : n-(k+1)+1=n-k := by omega
        have hm := h (n-(k+1)) ha
        rw [hb] at hm
        exact backward_closed (s (n-k)) (ih (by omega))
          (s (n-(k+1))) hm
    have hz := hr n (Nat.le_refl _)
    rw [Nat.sub_self,h0] at hz
    exact backward_endpoints.2.2 hz
  constructor
  · intro he
    exact exclude (he.symm ▸ backward_endpoints.1)
  · intro he
    exact exclude (he.symm ▸ backward_endpoints.2.1)

#print axioms twelve_forward_graph_obstruction
#print axioms twelve_spacedFour_graph_obstruction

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
  (graphMask l 12*4096+graphMask h 12)*graphBase g+graphDelay g d 12

/-- Every exact temporal forward witness is accepted by the literal
existing forward scan. The final low digit closes the temporal seam,
and the first high digit comes from the last growth slot. -/
theorem twelve_forward_of_decoded_cells
    (g s : Nat) (a b ln hn : Nat → Nat)
    (ha : a 0<10) (hret : a 12=a 0)
    (hb0 : b 0=(s%graphBase g)/10^(graphSlots g 12-1)%10)
    (hhn : ∀ t, t<12 → hn t≤1)
    (hl : ∀ t, t<12 →
      ln t=(a t+b t+(s/graphBase g/4096)/2^t%2)/10)
    (hh : ∀ t, t<12 →
      (a t+b t+hn t)/10=(s/graphBase g%4096)/2^t%2)
    (ha' : ∀ t, t<12 →
      a (t+1)=(a t+b t+(s/graphBase g/4096)/2^t%2)%10)
    (hb' : ∀ t, t<12 →
      b (t+1)=(if g/2^t%2=1 then
        (s%graphBase g)/10^(graphSlots g t)%10
        else (a t+b t+hn t)%10)) :
    graphPort g ln hn (fun t => (a t+b t+hn t)%10)∈twelveForward g s := by
  let l := s/base g/4096
  let h := s/base g%4096
  let d := s%base g
  let raw := fun t => (a t+b t+hn t)%10
  have go : ∀ fuel t, t+fuel=12 →
      graphPort g ln hn raw∈
        forwardScan g l h d (a 0) fuel t (a t) (b t)
          (graphMask ln t) (graphMask hn t) (graphDelay g raw t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro t ht
      have he : t=12 := by omega
      subst t
      simp [forwardScan,hret,graphPort,graphBase,encode]
    | succ fuel ih =>
      intro t ht
      have ht12 : t<12 := by omega
      have hj : hn t∈bits := by simp [bits] <;> omega
      have highEq : (a t+b t+hn t)/10=bit h t := hh t ht12
      have next := ih (t+1) (by omega)
      simp only [forwardScan,List.mem_flatMap]
      refine ⟨hn t,hj,?_⟩
      rw [if_pos highEq]
      have ea : a (t+1)=(a t+b t+bit l t)%10 := ha' t ht12
      have eb : b (t+1)=(if bit g t=1 then
          d/10^(growthBefore g t)%10 else raw t) := hb' t ht12
      have el : ln t=(a t+b t+bit l t)/10 := hl t ht12
      simpa only [graphMask,graphDelay,graphSlots,bit,raw,ea,eb,el] using next
  have hdigit : a 0∈digits := by simp [digits] <;> omega
  unfold twelveForward
  simp only [List.mem_flatMap]
  refine ⟨a 0,hdigit,?_⟩
  have z := go 12 0 (by decide)
  simpa only [l,h,d,graphMask,graphDelay,graphBase,graphSlots,hb0] using z

private def reverseMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => reverseMask f k+f (11-k)*2^(11-k)

private def reverseDelay (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => reverseDelay f k+
      (if (11-k)%4=3 then f (11-k)*10^((11-k)/4) else 0)

private theorem reverseMask_twelve (f : Nat → Nat) :
    reverseMask f 12=graphMask f 12 := by
  simp [reverseMask,graphMask] <;> omega

private theorem reverseDelay_twelve (f : Nat → Nat) :
    reverseDelay f 12=graphDelay 2184 f 12 := by
  simp [reverseDelay,graphDelay,graphSlots,growthBefore,bit] <;> omega

/-- Exact inverse witness for the spacedFour calendar. Every
growth phase consumes the NEW stored raw digit and writes the OLD
delayed digit, which is the next temporal phase's actual high input.
The scan restores both original digit streams at its temporal seam. -/
theorem twelve_backward_of_decoded_cells
    (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t<12 → a t<10) (hb : ∀ t, t<12 → b t<10)
    (hare : a 12=a 0) (hbre : b 12=b 0)
    (hli : ∀ t, t<12 → lin t≤1)
    (hl : ∀ t, t<12 →
      (a t+b t+lin t)/10=(s/1000/4096)/2^t%2)
    (ha' : ∀ t, t<12 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<12 →
      hout t=(a t+b t+(s/1000%4096)/2^t%2)/10)
    (hb' : ∀ t, t<12 →
      (a t+b t+(s/1000%4096)/2^t%2)%10=
        (if t%4=3 then (s%1000)/10^(t/4)%10 else b (t+1))) :
    graphPort 2184 lin hout (fun t => b (t+1))∈twelveBackward s := by
  let ll := s/1000/4096
  let hh' := s/1000%4096
  let d := s%1000
  let f := fun t => b (t+1)
  have goalCode : graphPort 2184 lin hout f =
      encode 2184 (reverseMask lin 12) (reverseMask hout 12) (reverseDelay f 12) := by
    rw [reverseMask_twelve,reverseMask_twelve,reverseDelay_twelve]
    rfl
  have go : ∀ fuel, fuel≤12 →
      graphPort 2184 lin hout f∈
        backwardScan ll hh' d (a 0) (b 0) fuel (fuel-1)
          (a fuel) (b fuel) (reverseMask lin (12-fuel))
          (reverseMask hout (12-fuel)) (reverseDelay f (12-fuel)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      rw [goalCode]
      simp [backwardScan]
    | succ t ih =>
      intro ht
      have ht12 : t<12 := by omega
      have hsub : t+1-1=t := by omega
      have hacc : 12-t=(12-(t+1))+1 := by omega
      rw [hsub]
      have hj : lin t∈bits := by simp [bits] <;> omega
      have hdigit : a t∈digits := by simp [digits]; have := ha t ht12; omega
      have ha0 := ha t ht12
      have hb0 := hb t ht12
      have carryEq : (a t+b t+lin t)/10=bit ll t := hl t ht12
      have outEq := ha' t ht12
      have totalEq : a (t+1)+10*bit ll t=a t+b t+lin t := by
        rw [outEq,←carryEq]
        omega
      have jle : lin t≤a (t+1)+10*bit ll t := by omega
      have qEq : a (t+1)+10*bit ll t-lin t=a t+b t := by omega
      have qBound : a t+b t≤18 := by omega
      have rawEq : (a t+b t+bit hh' t)%10=
          (if t%4=3 then d/10^(t/4)%10 else b (t+1)) := hb' t ht12
      have highEq : hout t=(a t+b t+bit hh' t)/10 := hh t ht12
      have splitEq : a t+b t-a t=b t := by omega
      have ale : a t≤a t+b t := by omega
      have idx : 11-(12-(t+1))=t := by omega
      have next := ih (by omega)
      simp only [backwardScan,List.mem_flatMap]
      refine ⟨lin t,hj,?_⟩
      rw [if_pos jle,qEq,if_pos (And.intro qBound rawEq)]
      simp only [List.mem_flatMap]
      refine ⟨a t,hdigit,?_⟩
      rw [if_pos (And.intro ale (show a t+b t-a t<10 by omega)),splitEq]
      rw [hacc] at next
      simpa only [reverseMask,reverseDelay,idx,highEq,f] using next
  have ha0 : a 0∈digits := by simp [digits]; have := ha 0 (by decide); omega
  have hb0 : b 0∈digits := by simp [digits]; have := hb 0 (by decide); omega
  unfold twelveBackward
  simp only [List.mem_flatMap]
  refine ⟨a 0,ha0,b 0,hb0,?_⟩
  have z := go 12 (by decide)
  simpa only [ll,hh',d,hare,hbre,reverseMask,reverseDelay] using z

#print axioms twelve_forward_of_decoded_cells
#print axioms twelve_backward_of_decoded_cells
end P196.OriginalMotifScalarTwelveGraph

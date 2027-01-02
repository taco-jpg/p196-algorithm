import Std
/-! Finite three-cap-pair potential. Whole-word adaptation is the companion paper.
The kernel execution of this draft is not claimed. -/
namespace EpochThreeColumnSlack
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure State where
  head : Nat
  x : Nat
  y : Nat
  z : Nat

def Valid (s : State) : Prop :=
  1 ≤ s.head ∧ s.head ≤ 18 ∧ s.x ≤ 17 ∧ s.y ≤ 18 ∧ s.z ≤ 18

instance (s : State) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

structure Cuts where
  b : Nat
  lx : Nat
  ly : Nat
  lz : Nat
  hx : Nat
  hy : Nat
  hz : Nat

def cuts (s : State) (a : Nat) : Cuts :=
  let lz := s.z + a
  let ly := s.y + lz / 10
  let lx := s.x + ly / 10
  let hx := s.x + 1
  let hy := s.y + hx / 10
  let hz := s.z + hy / 10
  ⟨if lx / 10 = 0 then 1 else 0,
    lx % 10, ly % 10, lz % 10, hx % 10, hy % 10, hz % 10⟩

def borrow (s : State) (a : Nat) : Nat := (cuts s a).b

def flat (s : State) (a h : Nat) : State :=
  let c := cuts s a
  if c.b = 1 then
    ⟨2*s.head+h, 17, c.lx+c.hx, c.ly+c.hy⟩
  else
    ⟨2*s.head+h, c.lx+c.hx, c.ly+c.hy, c.lz+c.hz⟩

def grow (s : State) (a : Nat) : State :=
  let c := cuts s a
  ⟨1+s.head%10, 9-c.b+c.hx, c.lx+c.hy, c.ly+c.hz⟩

private def rowCodes : Array Nat := #[
  0, 271386118150007, 328593657, 1899815857503256, 47079208,
  2306881199, 2306881192, 113037178751, 113037178408, 5538821758799,
  271402266298800, 1899815864091600, 271402265357608, 1899815575028007, 329554457,
  2306881200, 16148168400, 113037178800, 791260251600, 5538821761200,
  38771752328400, 1899815863268057, 3799631432531263, 94158416, 48039616,
  2306881591, 44310244535543, 276941088040792, 2171218130272751, 310174016728009,
  329554458, 129185344400, 1582520503200, 11077643522400, 77543504656800,
  542804532597600, 3799631727359657, 5428045353270568, 141237624, 4613899657,
  34273663543, 228381236391, 1598668671544, 5539151312856, 44308267208800,
  3799631728183200, 542806508041959, 1861044152251263, 5538821741992, 57,
  1628413597910449, 271402266318408, 1899815864228857, 40353607, 1899815864228849,
  40354007, 1899815864228457, 1899815864209249, 41314407, 1899815817149649,
  38771752331201, 1899024644330807, 271402266318400, 40353615, 40373215,
  791260251657, 1899799756414063, 1899815864228856, 1, 16148168401,
  1861044440491313, 1899815864226056, 3528229461178506, 542804532636808, 3799631728457714,
  80707214, 1905354685030057, 1899815865189249, 6725601, 807408420001,
  3799615620642863, 38787900499602, 3798840508556863, 1938587616560058, 3760860016342863,
  1900607124480514, 1899815864228800, 1899815864228865, 137257, 3799631439254063,
  6862858, 1899816193783314, 3799631721732113, 32296336802, 3799631439256863,
  1582520503314, 77543504662402, 3760860016477319, 3800422988709368, 5195414810459356,
  808668017547231, 5699447592686571, 121060821, 5602, 3799631728457600,
  277258, 5699447310202919, 13454003, 5699447592274800, 1899816193920571,
  3799631439256865, 16148168458, 807408417257, 3799631728452112, 1938587616562802,
  814206798955224, 4071033994776122, 40356407, 47079207, 38771752331200,
  113037178808, 271402259592807, 1899024603977257, 3760859976126513, 3799631728454912,
  3799631728457712, 2, 3760860023205719, 1899832012397258, 1938587609831656,
  1899702827050049, 1899815904582464, 3799631728438106, 87452423, 3528229462119698,
  542804532617208, 113077552023, 3799631398903258, 1899024684684414, 3798840468206058,
  1899815864231656, 3528229415060098, 271515303497216, 3799405654100098, 542804532636816,
  271402306672023, 3528229462139306, 80746430, 3528229462139298, 3799631728320458,
  1899815615381614, 56, 5699447592686400, 3799632058012171, 5622695348275826,
  3799631768811320, 116299108825203, 5699447592686568, 3, 3799631728418498,
  226121417216, 5699447498528147, 814206798955216, 2171218177626473, 5699221518309347,
  2442620396865673, 3799744765636522, 3528229462139314, 1899815864248465, 329691714,
  3799631728457713, 3799632057874912, 16616465284800, 2176756952308865, 116315256993603,
  1977359368891259, 5699447592686570, 3838403480788915, 5699447592686569, 7327861190597020,
  1080070283865639, 5699447592686572, 7599263456778171, 1084930842200783, 5699447639765779,
  7599263127360971, 1085609065273632, 5738219345017772, 7598472196663771, 4342436261094530,
  5970849859004979, 113037178807, 791260251258, 271402266318407, 1899815863268058,
  3799518691259298, 1899815904582463, 3799615613917319, 3533765976058906, 18407970393,
  1899832012279600, 807408420050, 38884789510009, 5660675840355370, 18455049599,
  5699447545607347, 44310574087199, 5699334555468547, 3799631728317656, 3805170550219314,
  814206799915624, 818954360465167, 7599263410777412, 7599263456915428, 1899815904585263,
  38771752331202, 32296336800, 3799518691278914, 3799631728457698, 3256827195820898,
  271402306672007, 542804485557608, 137200, 5699447592412049, 542804572990431,
  5697865401737714, 3799631768811263, 3799631728457715, 3799631728457768, 2373780617714,
  168, 3799627114695314, 11077643523200, 5699445285805371, 122982421,
  5699447592686171, 1938587616560059, 5699447579235369, 3799631735183315, 1899832012397256,
  1899928901407665, 5538821758807, 3799631728457706, 5698656372788407, 3799631728457771,
  1910893507752057, 6920643600, 1899848160565659, 1938603764728459, 48444505203,
  5699447592686547, 339111536424, 271628340676024, 5699447592686563, 2373780754971,
  5699447592686512, 3800422988709371, 5699447592686457, 1080070243512032, 7599263456915427,
  22153020518807, 5699447592686579, 7599150419736620, 22155281281599, 7599263456915371,
  7599263456915424, 2016131121222460, 5700238852938228, 4109805747107323, 7599166567905021,
  852978551286418, 7598585233724922, 1085608782798334, 5699447592706179, 9499079320183485,
  852980851461618, 9227677054689012, 1357011049097183, 5738332382196580, 852978551286474,
  5699447592686456, 7599263456915426, 3877175233120116, 155087009324804, 271402306672015,
  3760876124292113, 3799631439256864, 40373615, 3799520998159698, 271402306691623,
  3799631728457314, 113078493215, 3798049288661614, 5698656332434914, 80727222,
  3799631728456914, 3799631150056014, 807408420058, 3799599512828126, 5699447585960970,
  3798840219358814, 3799647876626115, 5738219338292168, 116331075607547, 5738203196849368,
  1085609065273681, 3799631728457665, 5428045326328947, 814206792229623, 3799631728477322,
  1899815864228914, 8403, 271402347064838, 1900607124617771, 411771,
  5699447592685371, 123943221, 5699447592678168, 38771765782403, 5699447592683768,
  5699447592627747, 5699447592666947, 5699447592412056, 988663371, 22152980165200,
  5699447633040175, 64592670804, 5699447592689368, 7599263450189827, 5738219345017768,
  64592673604, 7599263456895820, 7599263456915396, 271741377854832, 7599263456915420,
  814206846034432, 7599263456915200, 3839194741040572, 1085609064332440, 7599263456915036,
  16729502463608, 7599152726617420, 1085609059508831, 9460307609166691, 22155287046392,
  5699449899567771, 9499079321144285, 7599279605078336, 117106517248061, 7598472243740175,
  9460307568813084, 9499063213329487, 193858761655949, 9499079321144280, 5700238859663829,
  7599263457049880, 117106517245260, 9499079314421485, 891750303614819, 9497722874998571,
  1085608829877590, 10856090652599069, 1084930922907997, 9499079320183501, 9227677054747420,
  11166248523217534, 816289912678974, 11125910492670620, 1628409064894421, 9537851071553895,
  1085611372152081
]

private def rowMaps : Array Nat := #[
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  4840425644941386344038400, 7619545162893119518949183063552,
  671435872025433469905125898353639424, 1997418060825442771033069581137608704,
  1022678047142626698768931626229650423808, 1265514617173003319675090232912037313249280,
  46141812820037289937669717790830816660293681152, 526232212664995212498504717089667215193681166336,
  0, 280608314367533360295107601520553383549081470631936,
  49, 88365053513655488169611860584356878843140586340352,
  4129490500156, 87929967542853139249704792782736447452657964023808,
  321739825167574741582913, 24036147032987393303714697511680607808575397429248,
  283776426357012121786949, 339709216431513716172216791840722522919501884817408,
  74445898098634858595754444302, 322410730047660514295690675705143468611370251978240,
  692251419226304139947071628163159630, 322125503994574136262990347692134244136011832492032,
  1519373360601330781352331135220254305151398488, 597448118555679284057924808536295421996575125143552,
  48215785454400332232057599405562226584276226151, 673446560603335163999983391180237690775890333321728,
  398888344932667895661911868301293127148675777203764, 298742769633863159389960880053660746576324776978432,
  17073786, 88365053513655488169611860584356878843140586340352,
  398876932439206434062215437492662626769991642413620, 795904837790554412361255689887725746217165659334144,
  321740530479486570134153, 24036147032987393303714697511680607808575397429248,
  398876929738736179346362007816745555726172126714420, 135304715681751367576768494403684789409736342695936,
  25106107958741459334404757916334488213, 322410730047660514295690871551126246181296554378752,
  924835928137255020935325501593040069044659104519833, 376064275296346196109085993459984428913677551283712,
  1519376194515417767666995455966489148070870068, 1006668911618969925140224561806291171913226346561536,
  1019239799525384828888277378907954689357088462289509, 674464392704340050497370475833130288214183712180736,
  398888344932667895661911868301293127148675777203764, 298742769633863159389960880053660746576324776978432,
  17073786, 88365053513655488169611860584356878843140586340352,
  398876932439206434062215437492662626769991642413620, 795904837790554412361255689887725746217165659334144,
  321740530479486570134153, 24036147032987393303714697511680607808575397429248,
  1136330103579695874783164237926610867760284184091188, 135304715681751367576768494404164566885240317210628,
  25106107958741459426638478291056284821, 322410730047660514375552859365504698475588861397504,
  924835928137255036812015519676529931998317228594841, 376064275296346196136570738212607656853529300053504,
  1518722852370999920425458729373158662910295092, 1006668911622032466442513007977461543380112260464640,
  1019239799520195522792733067339446473690989888879205, 674464928975739023219668959876708727509729655179776,
  738025728615331012457820719380856376059302172798026, 298742769635908552560712478362468355260419502354944,
  2048527701832086095412, 88365053513655488169612269201283908587801637027840,
  398876932439206434062215437492662626769991642413669, 795904837790554412361255689887725746217165718080000,
  2629663723665165276546568713229637477821542890121, 1008198919176243815656489968153591281013761152909312,
  1136330111063174578864987764829257866244919402961644, 842671508139359626673648851942400844248416384739332,
  25106108007162264634628307307285009482, 1006668911625180078336622058387362615533082184092160,
  1457450513112029380537754875799272777666161687738981, 673446544934778383670548789801272522585563277871616,
  1486680550208048093066885619443066739722228300593765, 1539935911908593782004546784841609449021722725449728,
  1019241722101294738521873824398017752909231846668981, 1633472616640284383736800157111441034944141088922112,
  738025728615331012457820719380856376059302172798026, 298742769635908552560712478362468355260419502354944,
  2048527701832086095412, 88365053513655488169612269201283908587801637027840,
  398876932439206434062215437492662626769991642413669, 795904837790554412361255689887725746217165718080000,
  2629663723665165276546568713229637477821542890121, 1008198919176243815656489968153591281013761152909312,
  397712303115527868898752076207510739225211432082156, 842671508139359626673648851941918022339565248604160,
  25106108007162264634628307301110970954, 1006668911625180078336622058387362615533082179012096,
  1457450513112029380537754875799272777666161956174437, 673446544934778383670548789801272522585563277871616,
  1486680551209839381282128455879472168372644028693093, 1539935911905531240702258338670439077554836811546624,
  1019241722102485726806097109020342478220053840476853, 1633472080368885411014619277371594706774710562724352,
  738025728615331012457820719380856376059302172798026, 298742769635908552560712478362468355260419502354944,
  2048527701832086095412, 88365053513655488169612269201283908587801637027840,
  398876932439206434062215437492662626769991642413669, 795904837790554412361255689887725746217165718080000,
  2629663723665165276546568713229637477821542890121, 1008198919176243815656489968153591281013761152909312,
  397712303115527868898752076207510739225211432082156, 842671508139359626673648851941918022339565248604160,
  25106108007162264634628307301110970954, 1006668911625180078336531688764494656460774608732160,
  1457450513112025891314265940395106405172625902221925, 673446544934778367444621106879936183427762249058816,
  1486680551209839381282128455878291576013054803524197, 1539935911905446170110528104054573233902978869493760,
  1019001944490111125546079316977327695329326523824821, 1633472013466649815422749852764439888829626044783104,
  738025728615331012457820719380856376059302172798026, 298741208975749942110013681073573413125554889142784,
  2048527701832086095412, 88365053513655488169612269201284305684420150427648,
  398876932439206434062215437492662626781124197644901, 1702036054731350912207075721936708164487347552963072,
  2629663723665165276546568713230862452474091207242, 1008198929605755469773706994849685839538476696993792,
  397712303115527868898752076207510739229503239114988, 842673094541198729853017883190580593236152278607872,
  25106095964481562466448988635797191242, 1006668911625180078336531688764494656460774608732160,
  1457450513112025891314331551217188530327195555805797, 673446538314244636630842361736519821235279926970880,
  1486680551209839381282030658615188030971337772710501, 1539935911905446170110528104054573233902978869493760,
  1019001944484241278824398112588004940370143717514421, 1785468183749063718915933075366933322873843029252608,
  562645532135622662273378319430403243834720835926602, 845359981412488759105658763167689638330720032166912,
  2048527701832153758282, 1006668911609179476837490702055534404321031655260160,
  1457450513112025891314343930617581384129944546523749, 673446544804024867955250502294163259516524956535296,
  1837440938594069782018354554467371953428555865864805, 1006668920952149614455994503065837862515793830346752,
  1019000021912755015955926845001458075430742002317925, 673446547884941418059328826392512329287277069781504,
  1890054997537982287181248104637366386460606285036133, 1895261907122369052604372461165811926780692549074944,
  1932943438829218226095757159385891982980901760568021, 1960848386606503501642794449036832557147139295021568,
  1486680551223979080550092898242860563713265122228837, 1539935911905446170163873619725891964624698251149312,
  2085236476625760005524478676121400854607283233142618, 2167243881129138412980925599124841659804246964095488
]

private def headGroup (q : Nat) : Nat :=
  if q ≤ 1 then 0 else if q ≤ 3 then 1 else if q ≤ 6 then 2
  else if q ≤ 7 then 3 else if q ≤ 9 then 4 else if q ≤ 10 then 5
  else if q ≤ 13 then 6 else if q ≤ 15 then 7 else 8

def potential (s : State) : Nat :=
  let row := (rowMaps[headGroup s.head * 18 + s.x]! / 512 ^ s.y) % 512
  (rowCodes[row]! / 7 ^ s.z) % 7

theorem potential_bound (s : State) : potential s ≤ 6 := by
  unfold potential
  omega

def Checked (Q x : Nat) : Prop :=
  ∀ (y z : Fin 19) (a h : Fin 2),
    let s : State := ⟨Q,x,y.val,z.val⟩
    (2*Q+h.val ≤ 18 ∧ Valid (flat s a.val h.val) →
      potential s + 3*borrow s a.val ≤ potential (flat s a.val h.val)) ∧
    (9 ≤ Q ∧ Valid (grow s a.val) →
      potential s ≤ 2+potential (grow s a.val))

private theorem c1_0 : Checked 1 0 := by
  unfold Checked
  decide
private theorem c1_1 : Checked 1 1 := by
  unfold Checked
  decide
private theorem c1_2 : Checked 1 2 := by
  unfold Checked
  decide
private theorem c1_3 : Checked 1 3 := by
  unfold Checked
  decide
private theorem c1_4 : Checked 1 4 := by
  unfold Checked
  decide
private theorem c1_5 : Checked 1 5 := by
  unfold Checked
  decide
private theorem c1_6 : Checked 1 6 := by
  unfold Checked
  decide
private theorem c1_7 : Checked 1 7 := by
  unfold Checked
  decide
private theorem c1_8 : Checked 1 8 := by
  unfold Checked
  decide
private theorem c1_9 : Checked 1 9 := by
  unfold Checked
  decide
private theorem c1_10 : Checked 1 10 := by
  unfold Checked
  decide
private theorem c1_11 : Checked 1 11 := by
  unfold Checked
  decide
private theorem c1_12 : Checked 1 12 := by
  unfold Checked
  decide
private theorem c1_13 : Checked 1 13 := by
  unfold Checked
  decide
private theorem c1_14 : Checked 1 14 := by
  unfold Checked
  decide
private theorem c1_15 : Checked 1 15 := by
  unfold Checked
  decide
private theorem c1_16 : Checked 1 16 := by
  unfold Checked
  decide
private theorem c1_17 : Checked 1 17 := by
  unfold Checked
  decide
private theorem c2_0 : Checked 2 0 := by
  unfold Checked
  decide
private theorem c2_1 : Checked 2 1 := by
  unfold Checked
  decide
private theorem c2_2 : Checked 2 2 := by
  unfold Checked
  decide
private theorem c2_3 : Checked 2 3 := by
  unfold Checked
  decide
private theorem c2_4 : Checked 2 4 := by
  unfold Checked
  decide
private theorem c2_5 : Checked 2 5 := by
  unfold Checked
  decide
private theorem c2_6 : Checked 2 6 := by
  unfold Checked
  decide
private theorem c2_7 : Checked 2 7 := by
  unfold Checked
  decide
private theorem c2_8 : Checked 2 8 := by
  unfold Checked
  decide
private theorem c2_9 : Checked 2 9 := by
  unfold Checked
  decide
private theorem c2_10 : Checked 2 10 := by
  unfold Checked
  decide
private theorem c2_11 : Checked 2 11 := by
  unfold Checked
  decide
private theorem c2_12 : Checked 2 12 := by
  unfold Checked
  decide
private theorem c2_13 : Checked 2 13 := by
  unfold Checked
  decide
private theorem c2_14 : Checked 2 14 := by
  unfold Checked
  decide
private theorem c2_15 : Checked 2 15 := by
  unfold Checked
  decide
private theorem c2_16 : Checked 2 16 := by
  unfold Checked
  decide
private theorem c2_17 : Checked 2 17 := by
  unfold Checked
  decide
private theorem c3_0 : Checked 3 0 := by
  unfold Checked
  decide
private theorem c3_1 : Checked 3 1 := by
  unfold Checked
  decide
private theorem c3_2 : Checked 3 2 := by
  unfold Checked
  decide
private theorem c3_3 : Checked 3 3 := by
  unfold Checked
  decide
private theorem c3_4 : Checked 3 4 := by
  unfold Checked
  decide
private theorem c3_5 : Checked 3 5 := by
  unfold Checked
  decide
private theorem c3_6 : Checked 3 6 := by
  unfold Checked
  decide
private theorem c3_7 : Checked 3 7 := by
  unfold Checked
  decide
private theorem c3_8 : Checked 3 8 := by
  unfold Checked
  decide
private theorem c3_9 : Checked 3 9 := by
  unfold Checked
  decide
private theorem c3_10 : Checked 3 10 := by
  unfold Checked
  decide
private theorem c3_11 : Checked 3 11 := by
  unfold Checked
  decide
private theorem c3_12 : Checked 3 12 := by
  unfold Checked
  decide
private theorem c3_13 : Checked 3 13 := by
  unfold Checked
  decide
private theorem c3_14 : Checked 3 14 := by
  unfold Checked
  decide
private theorem c3_15 : Checked 3 15 := by
  unfold Checked
  decide
private theorem c3_16 : Checked 3 16 := by
  unfold Checked
  decide
private theorem c3_17 : Checked 3 17 := by
  unfold Checked
  decide
private theorem c4_0 : Checked 4 0 := by
  unfold Checked
  decide
private theorem c4_1 : Checked 4 1 := by
  unfold Checked
  decide
private theorem c4_2 : Checked 4 2 := by
  unfold Checked
  decide
private theorem c4_3 : Checked 4 3 := by
  unfold Checked
  decide
private theorem c4_4 : Checked 4 4 := by
  unfold Checked
  decide
private theorem c4_5 : Checked 4 5 := by
  unfold Checked
  decide
private theorem c4_6 : Checked 4 6 := by
  unfold Checked
  decide
private theorem c4_7 : Checked 4 7 := by
  unfold Checked
  decide
private theorem c4_8 : Checked 4 8 := by
  unfold Checked
  decide
private theorem c4_9 : Checked 4 9 := by
  unfold Checked
  decide
private theorem c4_10 : Checked 4 10 := by
  unfold Checked
  decide
private theorem c4_11 : Checked 4 11 := by
  unfold Checked
  decide
private theorem c4_12 : Checked 4 12 := by
  unfold Checked
  decide
private theorem c4_13 : Checked 4 13 := by
  unfold Checked
  decide
private theorem c4_14 : Checked 4 14 := by
  unfold Checked
  decide
private theorem c4_15 : Checked 4 15 := by
  unfold Checked
  decide
private theorem c4_16 : Checked 4 16 := by
  unfold Checked
  decide
private theorem c4_17 : Checked 4 17 := by
  unfold Checked
  decide
private theorem c5_0 : Checked 5 0 := by
  unfold Checked
  decide
private theorem c5_1 : Checked 5 1 := by
  unfold Checked
  decide
private theorem c5_2 : Checked 5 2 := by
  unfold Checked
  decide
private theorem c5_3 : Checked 5 3 := by
  unfold Checked
  decide
private theorem c5_4 : Checked 5 4 := by
  unfold Checked
  decide
private theorem c5_5 : Checked 5 5 := by
  unfold Checked
  decide
private theorem c5_6 : Checked 5 6 := by
  unfold Checked
  decide
private theorem c5_7 : Checked 5 7 := by
  unfold Checked
  decide
private theorem c5_8 : Checked 5 8 := by
  unfold Checked
  decide
private theorem c5_9 : Checked 5 9 := by
  unfold Checked
  decide
private theorem c5_10 : Checked 5 10 := by
  unfold Checked
  decide
private theorem c5_11 : Checked 5 11 := by
  unfold Checked
  decide
private theorem c5_12 : Checked 5 12 := by
  unfold Checked
  decide
private theorem c5_13 : Checked 5 13 := by
  unfold Checked
  decide
private theorem c5_14 : Checked 5 14 := by
  unfold Checked
  decide
private theorem c5_15 : Checked 5 15 := by
  unfold Checked
  decide
private theorem c5_16 : Checked 5 16 := by
  unfold Checked
  decide
private theorem c5_17 : Checked 5 17 := by
  unfold Checked
  decide
private theorem c6_0 : Checked 6 0 := by
  unfold Checked
  decide
private theorem c6_1 : Checked 6 1 := by
  unfold Checked
  decide
private theorem c6_2 : Checked 6 2 := by
  unfold Checked
  decide
private theorem c6_3 : Checked 6 3 := by
  unfold Checked
  decide
private theorem c6_4 : Checked 6 4 := by
  unfold Checked
  decide
private theorem c6_5 : Checked 6 5 := by
  unfold Checked
  decide
private theorem c6_6 : Checked 6 6 := by
  unfold Checked
  decide
private theorem c6_7 : Checked 6 7 := by
  unfold Checked
  decide
private theorem c6_8 : Checked 6 8 := by
  unfold Checked
  decide
private theorem c6_9 : Checked 6 9 := by
  unfold Checked
  decide
private theorem c6_10 : Checked 6 10 := by
  unfold Checked
  decide
private theorem c6_11 : Checked 6 11 := by
  unfold Checked
  decide
private theorem c6_12 : Checked 6 12 := by
  unfold Checked
  decide
private theorem c6_13 : Checked 6 13 := by
  unfold Checked
  decide
private theorem c6_14 : Checked 6 14 := by
  unfold Checked
  decide
private theorem c6_15 : Checked 6 15 := by
  unfold Checked
  decide
private theorem c6_16 : Checked 6 16 := by
  unfold Checked
  decide
private theorem c6_17 : Checked 6 17 := by
  unfold Checked
  decide
private theorem c7_0 : Checked 7 0 := by
  unfold Checked
  decide
private theorem c7_1 : Checked 7 1 := by
  unfold Checked
  decide
private theorem c7_2 : Checked 7 2 := by
  unfold Checked
  decide
private theorem c7_3 : Checked 7 3 := by
  unfold Checked
  decide
private theorem c7_4 : Checked 7 4 := by
  unfold Checked
  decide
private theorem c7_5 : Checked 7 5 := by
  unfold Checked
  decide
private theorem c7_6 : Checked 7 6 := by
  unfold Checked
  decide
private theorem c7_7 : Checked 7 7 := by
  unfold Checked
  decide
private theorem c7_8 : Checked 7 8 := by
  unfold Checked
  decide
private theorem c7_9 : Checked 7 9 := by
  unfold Checked
  decide
private theorem c7_10 : Checked 7 10 := by
  unfold Checked
  decide
private theorem c7_11 : Checked 7 11 := by
  unfold Checked
  decide
private theorem c7_12 : Checked 7 12 := by
  unfold Checked
  decide
private theorem c7_13 : Checked 7 13 := by
  unfold Checked
  decide
private theorem c7_14 : Checked 7 14 := by
  unfold Checked
  decide
private theorem c7_15 : Checked 7 15 := by
  unfold Checked
  decide
private theorem c7_16 : Checked 7 16 := by
  unfold Checked
  decide
private theorem c7_17 : Checked 7 17 := by
  unfold Checked
  decide
private theorem c8_0 : Checked 8 0 := by
  unfold Checked
  decide
private theorem c8_1 : Checked 8 1 := by
  unfold Checked
  decide
private theorem c8_2 : Checked 8 2 := by
  unfold Checked
  decide
private theorem c8_3 : Checked 8 3 := by
  unfold Checked
  decide
private theorem c8_4 : Checked 8 4 := by
  unfold Checked
  decide
private theorem c8_5 : Checked 8 5 := by
  unfold Checked
  decide
private theorem c8_6 : Checked 8 6 := by
  unfold Checked
  decide
private theorem c8_7 : Checked 8 7 := by
  unfold Checked
  decide
private theorem c8_8 : Checked 8 8 := by
  unfold Checked
  decide
private theorem c8_9 : Checked 8 9 := by
  unfold Checked
  decide
private theorem c8_10 : Checked 8 10 := by
  unfold Checked
  decide
private theorem c8_11 : Checked 8 11 := by
  unfold Checked
  decide
private theorem c8_12 : Checked 8 12 := by
  unfold Checked
  decide
private theorem c8_13 : Checked 8 13 := by
  unfold Checked
  decide
private theorem c8_14 : Checked 8 14 := by
  unfold Checked
  decide
private theorem c8_15 : Checked 8 15 := by
  unfold Checked
  decide
private theorem c8_16 : Checked 8 16 := by
  unfold Checked
  decide
private theorem c8_17 : Checked 8 17 := by
  unfold Checked
  decide
private theorem c9_0 : Checked 9 0 := by
  unfold Checked
  decide
private theorem c9_1 : Checked 9 1 := by
  unfold Checked
  decide
private theorem c9_2 : Checked 9 2 := by
  unfold Checked
  decide
private theorem c9_3 : Checked 9 3 := by
  unfold Checked
  decide
private theorem c9_4 : Checked 9 4 := by
  unfold Checked
  decide
private theorem c9_5 : Checked 9 5 := by
  unfold Checked
  decide
private theorem c9_6 : Checked 9 6 := by
  unfold Checked
  decide
private theorem c9_7 : Checked 9 7 := by
  unfold Checked
  decide
private theorem c9_8 : Checked 9 8 := by
  unfold Checked
  decide
private theorem c9_9 : Checked 9 9 := by
  unfold Checked
  decide
private theorem c9_10 : Checked 9 10 := by
  unfold Checked
  decide
private theorem c9_11 : Checked 9 11 := by
  unfold Checked
  decide
private theorem c9_12 : Checked 9 12 := by
  unfold Checked
  decide
private theorem c9_13 : Checked 9 13 := by
  unfold Checked
  decide
private theorem c9_14 : Checked 9 14 := by
  unfold Checked
  decide
private theorem c9_15 : Checked 9 15 := by
  unfold Checked
  decide
private theorem c9_16 : Checked 9 16 := by
  unfold Checked
  decide
private theorem c9_17 : Checked 9 17 := by
  unfold Checked
  decide
private theorem c10_0 : Checked 10 0 := by
  unfold Checked
  decide
private theorem c10_1 : Checked 10 1 := by
  unfold Checked
  decide
private theorem c10_2 : Checked 10 2 := by
  unfold Checked
  decide
private theorem c10_3 : Checked 10 3 := by
  unfold Checked
  decide
private theorem c10_4 : Checked 10 4 := by
  unfold Checked
  decide
private theorem c10_5 : Checked 10 5 := by
  unfold Checked
  decide
private theorem c10_6 : Checked 10 6 := by
  unfold Checked
  decide
private theorem c10_7 : Checked 10 7 := by
  unfold Checked
  decide
private theorem c10_8 : Checked 10 8 := by
  unfold Checked
  decide
private theorem c10_9 : Checked 10 9 := by
  unfold Checked
  decide
private theorem c10_10 : Checked 10 10 := by
  unfold Checked
  decide
private theorem c10_11 : Checked 10 11 := by
  unfold Checked
  decide
private theorem c10_12 : Checked 10 12 := by
  unfold Checked
  decide
private theorem c10_13 : Checked 10 13 := by
  unfold Checked
  decide
private theorem c10_14 : Checked 10 14 := by
  unfold Checked
  decide
private theorem c10_15 : Checked 10 15 := by
  unfold Checked
  decide
private theorem c10_16 : Checked 10 16 := by
  unfold Checked
  decide
private theorem c10_17 : Checked 10 17 := by
  unfold Checked
  decide
private theorem c11_0 : Checked 11 0 := by
  unfold Checked
  decide
private theorem c11_1 : Checked 11 1 := by
  unfold Checked
  decide
private theorem c11_2 : Checked 11 2 := by
  unfold Checked
  decide
private theorem c11_3 : Checked 11 3 := by
  unfold Checked
  decide
private theorem c11_4 : Checked 11 4 := by
  unfold Checked
  decide
private theorem c11_5 : Checked 11 5 := by
  unfold Checked
  decide
private theorem c11_6 : Checked 11 6 := by
  unfold Checked
  decide
private theorem c11_7 : Checked 11 7 := by
  unfold Checked
  decide
private theorem c11_8 : Checked 11 8 := by
  unfold Checked
  decide
private theorem c11_9 : Checked 11 9 := by
  unfold Checked
  decide
private theorem c11_10 : Checked 11 10 := by
  unfold Checked
  decide
private theorem c11_11 : Checked 11 11 := by
  unfold Checked
  decide
private theorem c11_12 : Checked 11 12 := by
  unfold Checked
  decide
private theorem c11_13 : Checked 11 13 := by
  unfold Checked
  decide
private theorem c11_14 : Checked 11 14 := by
  unfold Checked
  decide
private theorem c11_15 : Checked 11 15 := by
  unfold Checked
  decide
private theorem c11_16 : Checked 11 16 := by
  unfold Checked
  decide
private theorem c11_17 : Checked 11 17 := by
  unfold Checked
  decide
private theorem c12_0 : Checked 12 0 := by
  unfold Checked
  decide
private theorem c12_1 : Checked 12 1 := by
  unfold Checked
  decide
private theorem c12_2 : Checked 12 2 := by
  unfold Checked
  decide
private theorem c12_3 : Checked 12 3 := by
  unfold Checked
  decide
private theorem c12_4 : Checked 12 4 := by
  unfold Checked
  decide
private theorem c12_5 : Checked 12 5 := by
  unfold Checked
  decide
private theorem c12_6 : Checked 12 6 := by
  unfold Checked
  decide
private theorem c12_7 : Checked 12 7 := by
  unfold Checked
  decide
private theorem c12_8 : Checked 12 8 := by
  unfold Checked
  decide
private theorem c12_9 : Checked 12 9 := by
  unfold Checked
  decide
private theorem c12_10 : Checked 12 10 := by
  unfold Checked
  decide
private theorem c12_11 : Checked 12 11 := by
  unfold Checked
  decide
private theorem c12_12 : Checked 12 12 := by
  unfold Checked
  decide
private theorem c12_13 : Checked 12 13 := by
  unfold Checked
  decide
private theorem c12_14 : Checked 12 14 := by
  unfold Checked
  decide
private theorem c12_15 : Checked 12 15 := by
  unfold Checked
  decide
private theorem c12_16 : Checked 12 16 := by
  unfold Checked
  decide
private theorem c12_17 : Checked 12 17 := by
  unfold Checked
  decide
private theorem c13_0 : Checked 13 0 := by
  unfold Checked
  decide
private theorem c13_1 : Checked 13 1 := by
  unfold Checked
  decide
private theorem c13_2 : Checked 13 2 := by
  unfold Checked
  decide
private theorem c13_3 : Checked 13 3 := by
  unfold Checked
  decide
private theorem c13_4 : Checked 13 4 := by
  unfold Checked
  decide
private theorem c13_5 : Checked 13 5 := by
  unfold Checked
  decide
private theorem c13_6 : Checked 13 6 := by
  unfold Checked
  decide
private theorem c13_7 : Checked 13 7 := by
  unfold Checked
  decide
private theorem c13_8 : Checked 13 8 := by
  unfold Checked
  decide
private theorem c13_9 : Checked 13 9 := by
  unfold Checked
  decide
private theorem c13_10 : Checked 13 10 := by
  unfold Checked
  decide
private theorem c13_11 : Checked 13 11 := by
  unfold Checked
  decide
private theorem c13_12 : Checked 13 12 := by
  unfold Checked
  decide
private theorem c13_13 : Checked 13 13 := by
  unfold Checked
  decide
private theorem c13_14 : Checked 13 14 := by
  unfold Checked
  decide
private theorem c13_15 : Checked 13 15 := by
  unfold Checked
  decide
private theorem c13_16 : Checked 13 16 := by
  unfold Checked
  decide
private theorem c13_17 : Checked 13 17 := by
  unfold Checked
  decide
private theorem c14_0 : Checked 14 0 := by
  unfold Checked
  decide
private theorem c14_1 : Checked 14 1 := by
  unfold Checked
  decide
private theorem c14_2 : Checked 14 2 := by
  unfold Checked
  decide
private theorem c14_3 : Checked 14 3 := by
  unfold Checked
  decide
private theorem c14_4 : Checked 14 4 := by
  unfold Checked
  decide
private theorem c14_5 : Checked 14 5 := by
  unfold Checked
  decide
private theorem c14_6 : Checked 14 6 := by
  unfold Checked
  decide
private theorem c14_7 : Checked 14 7 := by
  unfold Checked
  decide
private theorem c14_8 : Checked 14 8 := by
  unfold Checked
  decide
private theorem c14_9 : Checked 14 9 := by
  unfold Checked
  decide
private theorem c14_10 : Checked 14 10 := by
  unfold Checked
  decide
private theorem c14_11 : Checked 14 11 := by
  unfold Checked
  decide
private theorem c14_12 : Checked 14 12 := by
  unfold Checked
  decide
private theorem c14_13 : Checked 14 13 := by
  unfold Checked
  decide
private theorem c14_14 : Checked 14 14 := by
  unfold Checked
  decide
private theorem c14_15 : Checked 14 15 := by
  unfold Checked
  decide
private theorem c14_16 : Checked 14 16 := by
  unfold Checked
  decide
private theorem c14_17 : Checked 14 17 := by
  unfold Checked
  decide
private theorem c15_0 : Checked 15 0 := by
  unfold Checked
  decide
private theorem c15_1 : Checked 15 1 := by
  unfold Checked
  decide
private theorem c15_2 : Checked 15 2 := by
  unfold Checked
  decide
private theorem c15_3 : Checked 15 3 := by
  unfold Checked
  decide
private theorem c15_4 : Checked 15 4 := by
  unfold Checked
  decide
private theorem c15_5 : Checked 15 5 := by
  unfold Checked
  decide
private theorem c15_6 : Checked 15 6 := by
  unfold Checked
  decide
private theorem c15_7 : Checked 15 7 := by
  unfold Checked
  decide
private theorem c15_8 : Checked 15 8 := by
  unfold Checked
  decide
private theorem c15_9 : Checked 15 9 := by
  unfold Checked
  decide
private theorem c15_10 : Checked 15 10 := by
  unfold Checked
  decide
private theorem c15_11 : Checked 15 11 := by
  unfold Checked
  decide
private theorem c15_12 : Checked 15 12 := by
  unfold Checked
  decide
private theorem c15_13 : Checked 15 13 := by
  unfold Checked
  decide
private theorem c15_14 : Checked 15 14 := by
  unfold Checked
  decide
private theorem c15_15 : Checked 15 15 := by
  unfold Checked
  decide
private theorem c15_16 : Checked 15 16 := by
  unfold Checked
  decide
private theorem c15_17 : Checked 15 17 := by
  unfold Checked
  decide
private theorem c16_0 : Checked 16 0 := by
  unfold Checked
  decide
private theorem c16_1 : Checked 16 1 := by
  unfold Checked
  decide
private theorem c16_2 : Checked 16 2 := by
  unfold Checked
  decide
private theorem c16_3 : Checked 16 3 := by
  unfold Checked
  decide
private theorem c16_4 : Checked 16 4 := by
  unfold Checked
  decide
private theorem c16_5 : Checked 16 5 := by
  unfold Checked
  decide
private theorem c16_6 : Checked 16 6 := by
  unfold Checked
  decide
private theorem c16_7 : Checked 16 7 := by
  unfold Checked
  decide
private theorem c16_8 : Checked 16 8 := by
  unfold Checked
  decide
private theorem c16_9 : Checked 16 9 := by
  unfold Checked
  decide
private theorem c16_10 : Checked 16 10 := by
  unfold Checked
  decide
private theorem c16_11 : Checked 16 11 := by
  unfold Checked
  decide
private theorem c16_12 : Checked 16 12 := by
  unfold Checked
  decide
private theorem c16_13 : Checked 16 13 := by
  unfold Checked
  decide
private theorem c16_14 : Checked 16 14 := by
  unfold Checked
  decide
private theorem c16_15 : Checked 16 15 := by
  unfold Checked
  decide
private theorem c16_16 : Checked 16 16 := by
  unfold Checked
  decide
private theorem c16_17 : Checked 16 17 := by
  unfold Checked
  decide
private theorem c17_0 : Checked 17 0 := by
  unfold Checked
  decide
private theorem c17_1 : Checked 17 1 := by
  unfold Checked
  decide
private theorem c17_2 : Checked 17 2 := by
  unfold Checked
  decide
private theorem c17_3 : Checked 17 3 := by
  unfold Checked
  decide
private theorem c17_4 : Checked 17 4 := by
  unfold Checked
  decide
private theorem c17_5 : Checked 17 5 := by
  unfold Checked
  decide
private theorem c17_6 : Checked 17 6 := by
  unfold Checked
  decide
private theorem c17_7 : Checked 17 7 := by
  unfold Checked
  decide
private theorem c17_8 : Checked 17 8 := by
  unfold Checked
  decide
private theorem c17_9 : Checked 17 9 := by
  unfold Checked
  decide
private theorem c17_10 : Checked 17 10 := by
  unfold Checked
  decide
private theorem c17_11 : Checked 17 11 := by
  unfold Checked
  decide
private theorem c17_12 : Checked 17 12 := by
  unfold Checked
  decide
private theorem c17_13 : Checked 17 13 := by
  unfold Checked
  decide
private theorem c17_14 : Checked 17 14 := by
  unfold Checked
  decide
private theorem c17_15 : Checked 17 15 := by
  unfold Checked
  decide
private theorem c17_16 : Checked 17 16 := by
  unfold Checked
  decide
private theorem c17_17 : Checked 17 17 := by
  unfold Checked
  decide
private theorem c18_0 : Checked 18 0 := by
  unfold Checked
  decide
private theorem c18_1 : Checked 18 1 := by
  unfold Checked
  decide
private theorem c18_2 : Checked 18 2 := by
  unfold Checked
  decide
private theorem c18_3 : Checked 18 3 := by
  unfold Checked
  decide
private theorem c18_4 : Checked 18 4 := by
  unfold Checked
  decide
private theorem c18_5 : Checked 18 5 := by
  unfold Checked
  decide
private theorem c18_6 : Checked 18 6 := by
  unfold Checked
  decide
private theorem c18_7 : Checked 18 7 := by
  unfold Checked
  decide
private theorem c18_8 : Checked 18 8 := by
  unfold Checked
  decide
private theorem c18_9 : Checked 18 9 := by
  unfold Checked
  decide
private theorem c18_10 : Checked 18 10 := by
  unfold Checked
  decide
private theorem c18_11 : Checked 18 11 := by
  unfold Checked
  decide
private theorem c18_12 : Checked 18 12 := by
  unfold Checked
  decide
private theorem c18_13 : Checked 18 13 := by
  unfold Checked
  decide
private theorem c18_14 : Checked 18 14 := by
  unfold Checked
  decide
private theorem c18_15 : Checked 18 15 := by
  unfold Checked
  decide
private theorem c18_16 : Checked 18 16 := by
  unfold Checked
  decide
private theorem c18_17 : Checked 18 17 := by
  unfold Checked
  decide

private theorem checked_all (Q x : Nat) (hQ : 1 ≤ Q ∧ Q ≤ 18) (hx : x ≤ 17) :
    Checked Q x := by
  have hq : Q = 1 ∨ Q = 2 ∨ Q = 3 ∨ Q = 4 ∨ Q = 5 ∨ Q = 6 ∨ Q = 7 ∨ Q = 8 ∨ Q = 9 ∨ Q = 10 ∨ Q = 11 ∨ Q = 12 ∨ Q = 13 ∨ Q = 14 ∨ Q = 15 ∨ Q = 16 ∨ Q = 17 ∨ Q = 18 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1_0
    · exact c1_1
    · exact c1_2
    · exact c1_3
    · exact c1_4
    · exact c1_5
    · exact c1_6
    · exact c1_7
    · exact c1_8
    · exact c1_9
    · exact c1_10
    · exact c1_11
    · exact c1_12
    · exact c1_13
    · exact c1_14
    · exact c1_15
    · exact c1_16
    · exact c1_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c2_0
    · exact c2_1
    · exact c2_2
    · exact c2_3
    · exact c2_4
    · exact c2_5
    · exact c2_6
    · exact c2_7
    · exact c2_8
    · exact c2_9
    · exact c2_10
    · exact c2_11
    · exact c2_12
    · exact c2_13
    · exact c2_14
    · exact c2_15
    · exact c2_16
    · exact c2_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3_0
    · exact c3_1
    · exact c3_2
    · exact c3_3
    · exact c3_4
    · exact c3_5
    · exact c3_6
    · exact c3_7
    · exact c3_8
    · exact c3_9
    · exact c3_10
    · exact c3_11
    · exact c3_12
    · exact c3_13
    · exact c3_14
    · exact c3_15
    · exact c3_16
    · exact c3_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4_0
    · exact c4_1
    · exact c4_2
    · exact c4_3
    · exact c4_4
    · exact c4_5
    · exact c4_6
    · exact c4_7
    · exact c4_8
    · exact c4_9
    · exact c4_10
    · exact c4_11
    · exact c4_12
    · exact c4_13
    · exact c4_14
    · exact c4_15
    · exact c4_16
    · exact c4_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c5_0
    · exact c5_1
    · exact c5_2
    · exact c5_3
    · exact c5_4
    · exact c5_5
    · exact c5_6
    · exact c5_7
    · exact c5_8
    · exact c5_9
    · exact c5_10
    · exact c5_11
    · exact c5_12
    · exact c5_13
    · exact c5_14
    · exact c5_15
    · exact c5_16
    · exact c5_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c6_0
    · exact c6_1
    · exact c6_2
    · exact c6_3
    · exact c6_4
    · exact c6_5
    · exact c6_6
    · exact c6_7
    · exact c6_8
    · exact c6_9
    · exact c6_10
    · exact c6_11
    · exact c6_12
    · exact c6_13
    · exact c6_14
    · exact c6_15
    · exact c6_16
    · exact c6_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c7_0
    · exact c7_1
    · exact c7_2
    · exact c7_3
    · exact c7_4
    · exact c7_5
    · exact c7_6
    · exact c7_7
    · exact c7_8
    · exact c7_9
    · exact c7_10
    · exact c7_11
    · exact c7_12
    · exact c7_13
    · exact c7_14
    · exact c7_15
    · exact c7_16
    · exact c7_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c8_0
    · exact c8_1
    · exact c8_2
    · exact c8_3
    · exact c8_4
    · exact c8_5
    · exact c8_6
    · exact c8_7
    · exact c8_8
    · exact c8_9
    · exact c8_10
    · exact c8_11
    · exact c8_12
    · exact c8_13
    · exact c8_14
    · exact c8_15
    · exact c8_16
    · exact c8_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c9_0
    · exact c9_1
    · exact c9_2
    · exact c9_3
    · exact c9_4
    · exact c9_5
    · exact c9_6
    · exact c9_7
    · exact c9_8
    · exact c9_9
    · exact c9_10
    · exact c9_11
    · exact c9_12
    · exact c9_13
    · exact c9_14
    · exact c9_15
    · exact c9_16
    · exact c9_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c10_0
    · exact c10_1
    · exact c10_2
    · exact c10_3
    · exact c10_4
    · exact c10_5
    · exact c10_6
    · exact c10_7
    · exact c10_8
    · exact c10_9
    · exact c10_10
    · exact c10_11
    · exact c10_12
    · exact c10_13
    · exact c10_14
    · exact c10_15
    · exact c10_16
    · exact c10_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c11_0
    · exact c11_1
    · exact c11_2
    · exact c11_3
    · exact c11_4
    · exact c11_5
    · exact c11_6
    · exact c11_7
    · exact c11_8
    · exact c11_9
    · exact c11_10
    · exact c11_11
    · exact c11_12
    · exact c11_13
    · exact c11_14
    · exact c11_15
    · exact c11_16
    · exact c11_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c12_0
    · exact c12_1
    · exact c12_2
    · exact c12_3
    · exact c12_4
    · exact c12_5
    · exact c12_6
    · exact c12_7
    · exact c12_8
    · exact c12_9
    · exact c12_10
    · exact c12_11
    · exact c12_12
    · exact c12_13
    · exact c12_14
    · exact c12_15
    · exact c12_16
    · exact c12_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c13_0
    · exact c13_1
    · exact c13_2
    · exact c13_3
    · exact c13_4
    · exact c13_5
    · exact c13_6
    · exact c13_7
    · exact c13_8
    · exact c13_9
    · exact c13_10
    · exact c13_11
    · exact c13_12
    · exact c13_13
    · exact c13_14
    · exact c13_15
    · exact c13_16
    · exact c13_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c14_0
    · exact c14_1
    · exact c14_2
    · exact c14_3
    · exact c14_4
    · exact c14_5
    · exact c14_6
    · exact c14_7
    · exact c14_8
    · exact c14_9
    · exact c14_10
    · exact c14_11
    · exact c14_12
    · exact c14_13
    · exact c14_14
    · exact c14_15
    · exact c14_16
    · exact c14_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c15_0
    · exact c15_1
    · exact c15_2
    · exact c15_3
    · exact c15_4
    · exact c15_5
    · exact c15_6
    · exact c15_7
    · exact c15_8
    · exact c15_9
    · exact c15_10
    · exact c15_11
    · exact c15_12
    · exact c15_13
    · exact c15_14
    · exact c15_15
    · exact c15_16
    · exact c15_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c16_0
    · exact c16_1
    · exact c16_2
    · exact c16_3
    · exact c16_4
    · exact c16_5
    · exact c16_6
    · exact c16_7
    · exact c16_8
    · exact c16_9
    · exact c16_10
    · exact c16_11
    · exact c16_12
    · exact c16_13
    · exact c16_14
    · exact c16_15
    · exact c16_16
    · exact c16_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c17_0
    · exact c17_1
    · exact c17_2
    · exact c17_3
    · exact c17_4
    · exact c17_5
    · exact c17_6
    · exact c17_7
    · exact c17_8
    · exact c17_9
    · exact c17_10
    · exact c17_11
    · exact c17_12
    · exact c17_13
    · exact c17_14
    · exact c17_15
    · exact c17_16
    · exact c17_17
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c18_0
    · exact c18_1
    · exact c18_2
    · exact c18_3
    · exact c18_4
    · exact c18_5
    · exact c18_6
    · exact c18_7
    · exact c18_8
    · exact c18_9
    · exact c18_10
    · exact c18_11
    · exact c18_12
    · exact c18_13
    · exact c18_14
    · exact c18_15
    · exact c18_16
    · exact c18_17

theorem flat_bound (s : State) (a h : Nat)
    (hs : Valid s) (ha : a ≤ 1) (hh : h ≤ 1)
    (hf : 2*s.head+h ≤ 18) (ht : Valid (flat s a h)) :
    potential s + 3*borrow s a ≤ potential (flat s a h) := by
  cases s with
  | mk Q x y z =>
    rcases hs with ⟨hQ0,hQ1,hx,hy,hz⟩
    have hc := checked_all Q x ⟨hQ0,hQ1⟩ hx
    exact (hc ⟨y, by omega⟩ ⟨z, by omega⟩
      ⟨a, by omega⟩ ⟨h, by omega⟩).1 ⟨hf,ht⟩

theorem growth_bound (s : State) (a : Nat)
    (hs : Valid s) (ha : a ≤ 1) (hg : 9 ≤ s.head)
    (ht : Valid (grow s a)) :
    potential s ≤ 2+potential (grow s a) := by
  cases s with
  | mk Q x y z =>
    rcases hs with ⟨hQ0,hQ1,hx,hy,hz⟩
    have hc := checked_all Q x ⟨hQ0,hQ1⟩ hx
    exact (hc ⟨y, by omega⟩ ⟨z, by omega⟩
      ⟨a, by omega⟩ ⟨0, by decide⟩).2 ⟨hg,ht⟩

inductive Path : State → State → Nat → Nat → Prop where
  | nil (s : State) : Path s s 0 0
  | flat {s t : State} {b g a h : Nat} :
      Valid s → a ≤ 1 → h ≤ 1 → 2*s.head+h ≤ 18 →
      Valid (flat s a h) → Path (flat s a h) t b g →
      Path s t (b+borrow s a) g
  | grow {s t : State} {b g a : Nat} :
      Valid s → a ≤ 1 → 9 ≤ s.head → Valid (grow s a) →
      Path (grow s a) t b g → Path s t b (g+1)

theorem path_budget {s t : State} {B G : Nat} (p : Path s t B G) :
    3*B+potential s ≤ 2*G+potential t := by
  induction p with
  | nil s => simp
  | @flat s t b g a h hs ha hh hf ht hp ih =>
    have he := flat_bound s a h hs ha hh hf ht
    omega
  | @grow s t b g a hs ha hg ht hp ih =>
    have he := growth_bound s a hs ha hg ht
    omega

theorem universal_budget {s t : State} {B G : Nat} (p : Path s t B G) :
    3*B ≤ 2*G+6 := by
  have hp := path_budget p
  have ht := potential_bound t
  omega

theorem terminal_finite : ∀ Q : Fin 19,
    2 ≤ Q.val → Q.val ≤ 8 → potential ⟨Q.val,9,9,9⟩ ≤ 2 := by decide

theorem terminal_bound (Q : Nat) (hQ : 2 ≤ Q ∧ Q ≤ 8) :
    potential ⟨Q,9,9,9⟩ ≤ 2 := by
  exact terminal_finite ⟨Q,by omega⟩ hQ.1 hQ.2

theorem source_2_8 : potential ⟨7,17,2,7⟩ = 3 := by decide

theorem variable_cap_budget (s s' m m' B G : Nat)
    (hstock : s=G+2*B) (hwidth : s'+2*m'=s+2*m+G)
    (hbudget : 3*B≤2*G+6) :
    10*s+14*m ≤ 7*s'+14*m'+12 := by omega

theorem three_cap_rank (r r' B G p0 pW : Nat)
    (hstock : 2*r=G+2*B) (hwidth : 2*r'=2*r+G)
    (hp : 3*B+p0≤2*G+pW) (hW : pW≤2) :
    10*r+p0≤7*r'+2 := by omega

#print axioms potential_bound
#print axioms flat_bound
#print axioms growth_bound
#print axioms path_budget
#print axioms universal_budget
#print axioms terminal_bound
#print axioms source_2_8
#print axioms variable_cap_budget
#print axioms three_cap_rank
end EpochThreeColumnSlack

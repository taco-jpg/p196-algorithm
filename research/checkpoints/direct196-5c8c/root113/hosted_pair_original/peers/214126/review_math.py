"""Read-only supplier contracts and independently derived decimal scalar checks."""
import itertools, re

def review_math(src,audit,bodies,contracts,P,private_path,decls,pin,need):
 donor='P196.Direct196Overflow.BTenEighteenZeroNineReturn';dd=decls(bodies[donor])
 aliases={'twoFourteenTwelveSixRoom':'actual_room_five_of_three',
          'twoFourteenTwelveSixCell':'ng_cell','twoFourteenTwelveSixInverse':'ng_old_inverse',
          'twoFourteenTwelveSixNgCut':'nongrowing_next_cut','twoFourteenTwelveSixGrowingCut':'growing_next_cut'}
 ars=[]
 for alias,name in aliases.items():
  e='macro "'+alias+'" : term => pure (mkIdent (mkPrivateNameCore\n  `'+donor+'\n  `Direct196Overflow.BTenEighteenZeroNineReturn.'+name+'))'
  need('alias.official_builder.'+alias,src.count(e)==1)
  need('alias.private_exists.'+alias,name in dd and dd[name]['private'])
  need('alias.no_proof_copy.'+alias,name not in decls(src))
  ars.append(dict(macro=alias,module=donor,declaration=name,source=pin(bodies[donor]),complete_declaration=dd[name]['text']))
 need('aliases.exact_five',len(re.findall(r'(?m)^macro ',src))==5)
 pb=private_path.read_bytes();p=pb.decode()
 official='def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n'
 need('official.private_name',official in p and 'def privateHeader : Name := `_private' in p)
 wanted={donor:['NgCell','ng_cell','ng_old_inverse','actual_room_five_of_three','nongrowing_next_cut','growing_next_cut'],
 'P196.Actual196FourteenSourceNineReturnSlice01':['short_forward_nongrowing','prefix_three','prefix_four','image_four','actual_width_four_positive','growing_four_frame'],
 'P196.Actual196FourteenSourceNineReturnSlice02':['actual_width_five_three'],
 'P196.Actual196FourteenSourceNineReturnSlice03':['growing_actual_interior_balance'],
 'P196.Actual196FourteenSourceNineReturnSlice05':['growing_actual_equal_balance'],
 'P196.Actual196BSecondNongrowingRootOneLowFourStepMode':['actual_head_one_growing_predecessor'],
 'P196.Actual196BSecondNongrowingRootOneGrowingRestriction':['growing_output_bounds'],
 'P196.Actual196FourteenSourceEighteenZeroReturnStructure':['overflow_uncons','actual_nongrowing_four_relation']}
 suppliers={}
 for m,names in wanted.items():
  ds=decls(bodies[m]);out={}
  for n in names:need('supplier.exists.'+n,n in ds);out[n]=ds[n]
  suppliers[m]=dict(source=pin(bodies[m]),declarations=out,original_authority=P['providers'][m]['authority'])
 need('ng_inverse.neutral_nine_guard','(notNine : y≠9)' in dd['ng_old_inverse']['text'])
 need('room.exact_distinctness','(outer : a≠c) (middle : b≠c)' in dd['actual_room_five_of_three']['text'])
 need('head_one.exact_guards','(ht : 0 < t) (hL : 2 ≤ L)' in suppliers['P196.Actual196BSecondNongrowingRootOneLowFourStepMode']['declarations']['actual_head_one_growing_predecessor']['text'])
 need('growing_bound.exact_upper','A ≤ v+1 ∧ v ≤ A+10' in suppliers['P196.Actual196BSecondNongrowingRootOneGrowingRestriction']['declarations']['growing_output_bounds']['text'])
 for name,term in {
  'same_head_one':'actual_head_one_growing_predecessor t n d positive',
  'same_nongrowing':'actual_nongrowing_four_relation t n 2 14 12 6 d room can head mode_two_fourteen_twelve_six',
  'same_deeper':'previous_one_seven_six_three (t-1) R r canR source'}.items():need(name+'.single_call',src.count(term)==1)
 for name,term in {
  'width5_reflection':'show n-1-1=3 by omega,d1,d3',
  'width6_reflection':'show n-1-2=3 by omega,d2,d3',
  'width7_center':'adD.2.2.2.2 3 (by omega) (by omega)',
  'reverse_normalization':'change b=(9*b+c)/10 at reverse',
  'zero_add_bridge':'by simpa only [Nat.zero_add] using q2'}.items():need(name,term in src)
 body=contracts['predicate_bodies']['OneSevenSixThreeEarlierAt']
 need('source_R7_corner','(R=7 → c=1 ∧ f=b)' in body)
 need('source_R8_corner','(R=8 → f=c)' in body)
 actual=[]
 # All four far bits and all three source coefficients are enumerated before
 # imposing the proposed family; low carries are computed from their definition.
 for q1,a,q2,b,q3,c,f in itertools.product(range(19),range(2),range(19),range(2),range(19),range(2),range(2)):
  l2=(q1+1)//10;l3=(q2+l2)//10;l4=(q3+l3)//10
  if (10+a)//10!=1:continue
  if (q1+1)%10+(10+a)%10!=7:continue
  if (q1+b)//10!=a:continue
  if (q2+l2)%10+(q1+b)%10!=6:continue
  if (q2+c)//10!=b:continue
  if (q3+l3)%10+(q2+c)%10!=3:continue
  if (q3+f)//10!=c:continue
  actual.append([a,b,c,f,q1,q2,q3,l2,l3,l4])
 actual.sort()
 family=sorted([a,b,c,f,6+9*a,9*b,3+9*c,a,b,c] for a,b,c,f in itertools.product(range(2),repeat=4) if b<=a and b<=c)
 need('scalar.exhaustive_growing_family',actual==family,dict(solutions=len(actual)))
 need('scalar.exact10',len(actual)==10)
 corner7=[r for r in actual if (3+9*r[2])%2==0 and r[3]==r[1]]
 corner8=[r for r in actual if r[3]==r[2]]
 need('scalar.R7_necessary_conditions',len(corner7)==3 and all(r[2]==1 for r in corner7))
 need('scalar.R8_necessary_conditions',len(corner8)==5)
 ng=[]
 for y in [2,14,12,6]:
  cells=[[x,a,b] for x,a,b in itertools.product(range(19),range(2),range(2)) if a==x//10 and 0==(x+b)//10 and y+10*a==2*x+b]
  need('scalar.ng_unique.'+str(y),cells==[[y//2,0,0]],cells)
  need('scalar.ng_guards.'+str(y),1<=y<=17 and y!=9)
  ng.append(dict(output=y,solutions=cells))
 emissions=[(a+1)%10+(11+z)%10 for a,z in itertools.product(range(19),range(2)) if (11+z)//10==1]
 need('scalar.growing_head2_second14_impossible',all(v<=12 and v!=14 for v in emissions))
 for r in actual:
  a,b,c,f,q1,q2,q3,l2,l3,l4=r
  need('scalar.cut_delays.'+''.join(map(str,r[:4])),(10+a)%10==a and l2==a and l3==b and l4==c and all(0<=x<10 for x in [(q1+b)%10,(q2+c)%10,(q3+f)%10]))
 return (dict(official_private_name_source=dict(path=str(private_path),**pin(pb)),official_builder=official,aliases=ars,used_suppliers=suppliers),
         dict(status='FINITE_SCALAR_DIAGNOSTICS_NOT_LEAN_ACCEPTANCE',growing_solutions=actual,width7_compatible_local_solutions=corner7,width8_compatible_local_solutions=corner8,nongrowing_cells=ng,growing_head2_second_possible_local_emissions=sorted(set(emissions)),qualification='Necessary local carry patterns only; no claim that every local pattern is realized by orbit 196. No original provider proof is executed.'))

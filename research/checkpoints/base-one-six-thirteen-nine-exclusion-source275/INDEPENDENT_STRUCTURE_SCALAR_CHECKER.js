function review275Structure(i,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,x)=>checks.push({label,pass:!!x});
 const s=i.source,R=new Function(i.types.reader.raw_text+";return makeTypeReader;")()();
 const name="same_selected_base_one_six_thirteen_excludes_nine",pub=R.declaration(s,name),parent=R.declaration(i.parent,"same_selected_base_one_six_twelve_thirteen_next_ports");
 const exactDecl=(x,n)=>{const start=x.indexOf("private theorem "+n+" "),tail=x.slice(start),m=/\n(?=(?:private )?(?:theorem|def)\s)/m.exec(tail);if(start<0)throw Error(n);return tail.slice(0,m?m.index:tail.length);};
 const copies=["row_bit","row_high","row_low","row_ng","row_grow","inside_extended"];
 for(const n of copies)eq("Exact accepted264 helper copy "+n,exactDecl(s,n),exactDecl(i.source264,n));
 eq("Two exact current imports",s.split("\n").filter(x=>/^import /.test(x)),["import OneEightLow111BaseOneSixTwelveThirteenNextPortsCore","import HeadTenTransientReflectedCarries"]);
 eq("One public theorem",Array.from(s.matchAll(/^theorem\s+(\w+)/gm)).map(x=>x[1]),[name]);
 eq("Four new private Nat-only helpers",Array.from(s.matchAll(/^private theorem\s+(\w+)/gm)).map(x=>x[1]).filter(n=>!copies.includes(n)),["ten_before_four_low_zero","q_small_B_small","four_then_small_B_contradiction","low010_high101_large_q"]);
 for(const n of ["ten_before_four_low_zero","q_small_B_small","four_then_small_B_contradiction","low010_high101_large_q"]){const d=R.declaration(s,n);ok("Scalar helpers contain no column function "+n,d.groups.every(g=>!/\bcarry\b|nextColumns|Admissible/.test(g.type)));eq("Private scalar theorem only "+n,/^private theorem /.test(exactDecl(s,n)),true);}
 eq("No public omega",/\bomega\b/.test(pub.body),false);
 eq("No unsupported proof escape",/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(R.strip(s)),false);
 eq("Strict source options",s.split("\n").filter(x=>/^set_option /.test(x)),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"]);
 const expectedPieces=[
 ["Parent exact22 application","have parent := same_selected_base_one_six_twelve_thirteen_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"],
 ["Whole parent returned unchanged","refine ⟨parent,?_⟩"],
 ["Original conclusion guards","intro pOne qEleven uNineEarlier qFifteen uSix qThirteen uNineHere"],
 ["Actual parent Q13 selection","parent.2 pOne qEleven uNineEarlier qFifteen uSix (Or.inr qThirteen)"],
 ["Same n index","let n := (((((finish+1)+1)+1)+1)+1)"],
 ["Same successor j","let j := n+1"],
 ["Physical next k","let k := j+1"],
 ["Actual parent extra room","obtain ⟨kRoom,_matchedJ,_uLower,_uUpper⟩ := room\n  change k<W at kRoom"],
 ["Q13 result is selected","have actualThirteen := thirteen qThirteen"],
 ["Same Q9-dependent B4 pin","obtain ⟨oldEOne,bFour⟩ := actualThirteen.1 qNine"],
 ["Reflected Q at same k","change carry Q (L-k)=1 at oldEOne"],
 ["B10 from exact prior Q13","have bTen : B n=10 := by\n    simpa only [qThirteen,Nat.reduceSub] using bCurrent"],
 ["B admissibility from actual Q growth","have next := NormalizationBridge.admissible_next Q L hQ\n    simpa only [nextWidth,hcQ,Nat.one_ne_zero,if_false] using next"],
 ["C admissibility from actual B nongrowth","have next := NormalizationBridge.admissible_next B N hB\n    simpa only [nextWidth,hcB,if_pos rfl] using next"],
 ["Actual B row at n","change C n=(B n+carry B n)%10+(B n+carry B (N-j))%10 at row"],
 ["Exact B10/B4 reflected substitution","simpa only [bTen,highBj,bFour] using row"],
 ["Derived C low carry","exact row.trans (ten_before_four_low_zero\n      (carry B n) (carry C n) (carry B (N-k)) (C n)\n        bLowNBit cLowNBit zBit cRowN)"],
 ["Same Q reflected high","(row_high Q L k hQ kL).symm.trans oldEOne"],
 ["Q-grow row at actual j","have row := row_grow Q L j hQ kL hcQ"],
 ["Q9/reflected1 emission gives Bk","simpa only [qLowK,qNine,oldEOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using row"],
 ["Actual B reflected carry at k","have highBk : carry B (N-k)=(B k+f)/10 := row_high B N k hB kN"],
 ["Actual C reflected carry at k","have highCk : carry C (N-k)=(C k+g)/10 := row_high C N k hC kN"],
 ["Cj same actual row","change C j=(B j+carry B j)%10+(B j+carry B (N-k))%10 at row"],
 ["Ck same actual row","change C k=(B k+carry B k)%10+(B k+f)%10 at row"],
 ["Dj uses derived zero carry","simpa only [cLowJ,highCk,Nat.add_zero] using row"],
 ["Q small cut","have bSmall := q_small_B_small (Q k) (B k) e eBit qHighK bRowK qSmall"],
 ["Existing global smallness at actual j","(B k) f g (C j) (C k) (D j) bSmall fBit gBit cRowJ cRowK dRowJ (hsmall j jN)"],
 ["Same Matched3 phase with derived room","same_matched_ancestor_phase_step P U W j 3\n    hP kRoom hGrowP hPU (by decide) matchedThree"],
 ["Actual reflected U bit","(row_high U L k hU kL).symm.trans oldAOne"],
 ["Actual reflected T bit","(row_high T L k hT kL).symm.trans oldBZero"],
 ["Actual reflected R bit","(row_high R L k hR kL).symm.trans oldCOne"],
 ["Large-Q scalar applies exact coupled rows","obtain ⟨uThirteen,aOne⟩ := low010_high101_large_q\n    (U k) (T k) (R k) (Q k) a b c\n      uBound aBit bBit cBit uHighK tHighK rHighK tRowK rRowK qRowK qLarge"],
 ["Accepted HeadTen13 exact actual-index arguments","P196.Research.HeadTenTransientReflectedCarries.same_head_ten_upper_reflected_zero\n      P U W L k hP hU hLW hGrowP hPU hP0 kRoom upper.1"],
 ["Contradiction is the same actual carry","change a=0 at zero\n    have impossible : (1:Nat)=0 := aOne.symm.trans zero\n    cases impossible"]
 ];
 for(const [label,piece]of expectedPieces)ok(label,pub.body.includes(piece));
 for(const term of ["twelve.2.1","thirteenHere.2.1","fourteen.2.1"])ok("U9 excludes other actual parent alternatives "+term,pub.body.includes("uNineHere.symm.trans "+term));
 eq("Exactly one HeadTen supplier call",(pub.body.match(/same_head_ten_upper_reflected_zero/g)||[]).length,1);
 eq("D-small is consumed at j only",(pub.body.match(/hsmall\s+[a-z]+\s+[a-zA-Z]+/g)||[]),["hsmall j jN"]);
 ok("Matched and Lower alternatives eliminated before supplier",pub.body.includes("have upperTwelve : U k≤12")&&pub.body.includes("have impossible : (14:Nat)=3"));
 eq("Parent proof is not pasted",s.includes(parent.body),false);
 return{schema:"p196-source275-genuine-current-proof-structure-v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,exact_old_helper_copies:6,new_private_Nat_helpers:4,public_omega:0,native_execution:0,old_suite_execution:0};
}
function review275ScalarCases(){
 const cells=[],div=(a,b)=>Math.floor(a/b);
 for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const cn=(10+x)%10+(10+div(4+z,10))%10,conclusion=div(cn+y,10)===0;cells.push({helper:"ten_before_four_low_zero",x,y,z,cn,antecedent:true,conclusion,pass:conclusion});}
 for(let q=0;q<=12;q++)for(let e=0;e<=1;e++){const b=(q+1)%10,antecedent=div(q+e,10)===1,conclusion=b<=3;cells.push({helper:"q_small_B_small",q,e,b,antecedent,conclusion,pass:!antecedent||conclusion});}
 for(let b=0;b<=3;b++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++){const cj=5+(4+div(b+f,10))%10,ck=b%10+(b+f)%10,d=cj%10+(cj+div(ck+g,10))%10,contradictsSmall=d>9;cells.push({helper:"four_then_small_B_contradiction",b,f,g,cj,ck,d,antecedent:true,conclusion:contradictsSmall,pass:contradictsSmall});}
 for(let u=0;u<=13;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10,antecedent=div(u+a,10)===1&&div(t+b,10)===0&&div(r+c,10)===1&&q>=13,conclusion=u===13&&a===1;cells.push({helper:"low010_high101_large_q",u,a,b,c,t,r,q,antecedent,conclusion,pass:!antecedent||conclusion});}
 return{schema:"p196-source275-genuine-current-scalar-DATA-v1",qualification:"Independent bounded checks of the four new isolated Nat implications. Row values are computed from the helper equalities; local rows are not full original22 histories or an actual196 orbit.",total:cells.length,applicable:cells.filter(x=>x.antecedent).length,failed:cells.filter(x=>!x.pass),groups:Object.fromEntries([...new Set(cells.map(x=>x.helper))].map(k=>[k,{total:cells.filter(x=>x.helper===k).length,applicable:cells.filter(x=>x.helper===k&&x.antecedent).length}])),cells,native_execution:0};
}

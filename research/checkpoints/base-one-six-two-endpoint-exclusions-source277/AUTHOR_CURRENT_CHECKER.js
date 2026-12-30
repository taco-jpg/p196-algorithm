function checkSource277(i,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,x)=>checks.push({label,pass:!!x});
 const R=new Function(i.types.reader.text+";return makeTypeReader;")()(),defs={};
 for(const[name,d]of Object.entries(i.types.definitions)){defs[name]=name==="Matched"?{params:d.params,ast:R.parse(d.expression)}:R.defFrom(d.declaration,name);eq("Definition parameter list "+name,defs[name].params,d.params);}
 eq("Complete current source pin",H.fingerprint(i.source),i.types.source);eq("Complete full audit pin",H.fingerprint(i.audit),i.types.audit);
 const name="same_selected_base_one_six_excludes_two_endpoints",pn="same_selected_base_one_six_twelve_thirteen_next_ports";
 const s=R.declaration(i.source,name),a=R.declaration(i.audit,name+"_literal"),p=R.declaration(i.parent,pn),pa=R.declaration(i.parentAudit,pn+"_literal");
 const norm=R.normalizer(defs),plain=R.normalizer({});
 eq("Original22/full22 counts",[s.groups.length,a.groups.length,p.groups.length],[22,22,22]);
 for(let n=0;n<22;n++){eq("Original input name "+n,s.groups[n].name,p.groups[n].name);eq("Original input type "+n,plain(s.groups[n].ast),plain(p.groups[n].ast));eq("Literal input name "+n,s.groups[n].name,a.groups[n].name);eq("Full literal input type "+n,norm(s.groups[n].ast),plain(a.groups[n].ast));}
 eq("Whole272 source result first conjunct",plain(s.resultAst[2]),plain(p.resultAst));eq("Whole272 literal first conjunct",plain(a.resultAst[2]),plain(pa.resultAst));
 eq("Entire full result expanded",norm(s.resultAst),plain(a.resultAst));
 eq("Exact two endpoint conclusion",plain(s.resultAst[3]),plain(R.parse(i.guard)));
 eq("Full literal exact original22 application",a.body.replace(/\s+/g," ").trim(),"by exact "+name+" P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit");
 eq("Sole272 import",i.source.split("\n").filter(x=>/^import /.test(x)),["import OneEightLow111BaseOneSixTwelveThirteenNextPortsCore"]);
 eq("Source2 queries",i.source.split("\n").filter(x=>/^#/.test(x)),["#check "+name,"#print axioms "+name]);
 eq("Audit2 queries",i.audit.split("\n").filter(x=>/^#/.test(x)),["#check "+name+"_literal","#print axioms "+name+"_literal"]);
 eq("No public omega",/\bomega\b/.test(s.body),false);eq("No proof escapes",/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(R.strip(i.source)),false);
 for(const cp of i.copies){ok("Whole copied declaration "+cp.name,i.source.includes(cp.text));eq("Copied helper new credit "+cp.name,cp.new_credit,0);}
 for(const name of ["thirteen_six_reflected_zero","fourteen_fourteen_reflected_zero","large_matched_positive","large_matched_not_one"]){const d=R.declaration(i.source,name);ok("Nat-only private helper "+name,d.groups.every(x=>!/\bcarry\b|nextColumns|Admissible/.test(x.type)));ok("Private helper declaration "+name,new RegExp("^private theorem "+name+"\\b","m").test(i.source));}
 const req=[
 ["Whole current parent call","have parent := same_selected_base_one_six_twelve_thirteen_next_ports"],
 ["Actual Q13 state","parent.2 pOne qEleven uNineEarlier qFifteen uSix (Or.inr qThirteen)"],
 ["Whole parent returned","refine ⟨parent,?_⟩"],
 ["Same n","let n := (((((finish+1)+1)+1)+1)+1)"],
 ["Same j","let j := n+1"],
 ["Physical k","let k := j+1"],
 ["Parent room, no caller room","change k<W at kRoom"],
 ["Same actual phase","same_matched_ancestor_phase_step P U W j base\n      hP kRoom hGrowP hPU baseUpper matched"],
 ["Exact reflected U","(row_high U L k hU kL).symm.trans aZero"],
 ["Exact reflected T","(row_high T L k hT kL).symm.trans bZero"],
 ["Exact reflected R","(row_high R L k hR kL).symm.trans cZero"],
 ["Physical U row","change T k=(U k+carry U k)%10+(U k+aNext)%10 at row"],
 ["Physical T row","change R k=(T k+carry T k)%10+(T k+bNext)%10 at row"],
 ["Definitional q only","(U k) (T k) (R k) (R k%10+(R k+cNext)%10)\n      aNext bNext cNext positive uHigh tHigh rHigh tRow rRow rfl"],
 ["Only U1 scalar projection","exact large_matched_not_one base (U k) baseLower lower forced.1"],
 ["Exact13/6 scalar call","a b c (R j) aBit bBit cBit rForm (qSix.symm.trans qRow)"],
 ["Exact14/14 scalar call","b c (R j) bBit cBit rForm (qFourteen.symm.trans qRow)"],
 ["Matched7 contradiction","exact reject 7 (by decide) (by decide) matchedSeven uLow tLow aZero bZero cZero"],
 ["Matched8 contradiction","exact reject 8 (by decide) (by decide) matchedEight uLow tLow aZero bZero cZero"],
 ["Actual special Q9 preserved","have impossible : (14:Nat)=9 := qFourteen.symm.trans qNine"]
 ];for(const[label,x]of req)ok(label,s.body.includes(x));
 const reached=new Set();function visit(x){if(!Array.isArray(x))return;if(x[0]==="id"&&defs[x[1]]&&!reached.has(x[1])){reached.add(x[1]);visit(defs[x[1]].ast);}for(const y of x)if(Array.isArray(y))visit(y);}s.groups.forEach(x=>visit(x.ast));visit(s.resultAst);
 eq("Nine complete definition entries",Object.keys(defs).length,9);eq("Eight reached definitions",reached.size,8);eq("Unused UpperMismatch",reached.has("UpperMismatch"),false);
 const cells=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const r=13+2*a+b,antecedent=r%10+(r+c)%10===6,conclusion=a===0&&b===0&&c===0;cells.push({helper:"thirteen_six_reflected_zero",a,b,c,r,antecedent,conclusion,pass:!antecedent||conclusion});}
 for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const r=17+b,antecedent=r%10+(r+c)%10===14,conclusion=b===0&&c===0;cells.push({helper:"fourteen_fourteen_reflected_zero",b,c,r,antecedent,conclusion,pass:!antecedent||conclusion});}
 const selected=[{Uj:13,Qj:6,Tj:6,Rj:13,base:7,a:0,b:0,c:0,forced_next_U:1,phase_requires_base_le_next_U_plus_one:true,contradiction:!(7<=2)},{Uj:14,Qj:14,Tj:8,Rj:17,base:8,a:0,b:0,c:0,forced_next_U:1,phase_requires_base_le_next_U_plus_one:true,contradiction:!(8<=2)}];
 return{schema:"p196-source277-current-author-interface-evidence-v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,new_scalar_cells:cells,current_selected_endpoint_conflicts:selected,scalar_failures:cells.filter(x=>!x.pass),full_result_fingerprints:{expanded:H.fingerprint(JSON.stringify(norm(s.resultAst))),literal:H.fingerprint(JSON.stringify(plain(a.resultAst)))},original_inputs:22,full_literal_inputs:22,reached:Array.from(reached),public_omega:0,qualified_local_arithmetic:true,native_execution:0,old_suite_execution:0};
}

function checkSeventhColumn(I,U,X,H){
 const R=U.makeTypeReader(),syntax=U.scheduledTypeSyntax,ann=U.scheduledNatAnnotations,c=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>{c.push({name,pass:!!pass});if(!pass)throw Object.assign(Error(name),{checks:c});};
 const d=R.defFrom(I.foundation.body,"Canonical"),norm=a=>R.normalizer({Canonical:{params:d.params,ast:ann(d.ast)}})(ann(a));
 const all=q=>q.groups.reduceRight((a,g)=>["bind","∀",g.name,g.ast,a],q.resultAst);
 const n="actual_five_nine_eight_same_seventh_column_restriction",old="actual_five_nine_eight_same_unique_earlier_six";
 const s=I.source.body,a=I.audit.body,sd=R.declaration(syntax(s),n),ad=R.declaration(syntax(a),n+"_literal"),pd=R.declaration(syntax(I.parent_source.body),old);
 check("full original10",sd.groups.length===10&&ad.groups.length===10&&pd.groups.length===10);
 for(let i=0;i<10;i++){
  check("complete full input "+i,same(norm(sd.groups[i].ast),norm(ad.groups[i].ast)));
  check("whole parent input "+i,same(norm(sd.groups[i].ast),norm(pd.groups[i].ast)));
 }
 check("complete full result",same(norm(all(sd)),norm(all(ad))));
 check("literal exact application",ad.body==="P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction."+n+" t L a z d hL ha hz hd hp");
 const expected=JSON.parse(JSON.stringify(pd.resultAst));let e=expected;
 while(e[0]==="op"&&e[1]==="∧")e=e[3];const f=e[4];
 check("SAME parent e/f binder shape",e[0]==="bind"&&f[0]==="bind");
 const tailText="13≤L ∧ 9≤columnSum e L 6 ∧ columnSum e L 6≤17 ∧ columnSum f (L-1) 6≠0 ∧ columnSum f (L-1) 6≠9 ∧ columnSum d L 6≤16 ∧ (columnSum d L 6=0 → columnSum e L 6=9 ∧ (columnSum f (L-1) 6=1 ∨ columnSum f (L-1) 6=10) ∧ carry (columnSum e L) (L-7)=1) ∧ (columnSum d L 6=0 → 14≤L ∧ (columnSum f (L-1) 6=1 → 15≤L))";
 f[4]=X.appendScheduledAttachmentConjunction(f[4],R.parse(tailText));
 check("whole parent and exact SAME-index tail",same(norm(expected),norm(sd.resultAst)));

 function proof(name){
  const start=s.indexOf("theorem "+name+"\n");if(start<0)throw Error("raw proof "+name);
  const rest=s.slice(start),next=rest.slice(1).search(/\n(?:private theorem|theorem|#check) /);
  const block=next<0?rest:rest.slice(0,next+1);return block.slice(block.indexOf(":=")+2).trim();
 }
 const main=proof(n),core=proof("same_two_maps_seventh"),width=proof("unique_width"),zeroWidth=proof("zero_case_width"),scalar=proof("seventh_scalar");
 check("parent called once",main.split(old).length===2);
 check("same selected e/f retained",main.includes("exact ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation"));
 check("room internal from canonical symmetry",main.includes("unique_width L (columnSum f (L-1))")&&main.includes("oldRoom admissibleF fFour fFive"));
 check("width10 reflected13/17 contradiction",width.includes("change q 4=q 5 at symmetry")&&width.includes("(13:Nat)≠17"));
 check("width11 center odd17 contradiction",width.includes("admissible.2.2.2.2 5")&&width.includes("(17:Nat)%2≠0"));
 check("zero width12 reflected17 contradiction",zeroWidth.includes("change q 5=q 6 at symmetry")&&zeroWidth.includes("L=13"));
 check("zero x1 width13 center contradiction",zeroWidth.includes("admissible.2.2.2.2 6")&&zeroWidth.includes("(1:Nat)%2≠0"));
 check("actual growing f row",core.includes("folded_emission_overflow F (L-1) 6 sixF growF")&&core.includes("(mapF 6 sixE).symm.trans emittedF"));
 check("actual flat e column5 row",core.includes("folded_emission_no_overflow E L 5 fiveE")&&core.includes("(mapE 5 fiveE).symm.trans emittedE5"));
 check("actual flat e column6 row",core.includes("folded_emission_no_overflow E L 6 sixE")&&core.includes("(mapE 6 sixE).symm.trans emittedE6"));
 check("reflected e carry comes from actual d5",core.includes("reflected_one _ highBound rowFive")&&main.includes("change columnSum d L 5=10*a+5*z at row"));
 check("actual reflected F6 carry equation",core.includes("folded_carry_transition F (L-1) 6 sixF"));
 check("actual reflected E6 carry equation",core.includes("folded_carry_transition E L 6 sixE"));
 check("actual e reflected boundary preserved",core.includes("have indexSix : L-1-6=L-7")&&core.includes("rw [indexSix] at result"));
 check("Nat-only closed substitutions",scalar.includes("bounded_nineteen x xBound")&&["bit_cases b bBound","bit_cases c cBound","bit_cases y yBound","cases vRow","cases wRow","simp_all"].every(x=>scalar.includes(x)));
 check("scalar avoids broad omega",!scalar.includes("omega"));
 check("zero conclusion remains conditional",main.includes("have zeroRoom : columnSum d L 6=0 →")&&main.includes("(zeroRow zero).2.1"));
 const cells=JSON.parse(I.scalar_evidence.body);
 check("new152 scalar cells retained",cells.visited===152&&cells.applicable===64&&cells.rows.length===152&&cells.rows.every(r=>r.pass));
 const ns="P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction",queries=x=>R.strip(x).split("\n").filter(v=>/^#/.test(v.trim())).map(v=>v.trim());
 check("source exact2 outputs",same(queries(s),["#check "+ns+"."+n,"#print axioms "+ns+"."+n]));
 check("audit exact2 outputs",same(queries(a),["#check "+ns+"LiteralAudit."+n+"_literal","#print axioms "+ns+"LiteralAudit."+n+"_literal"]));
 check("sole current parent import",same(s.match(/^import .+$/gm),["import Actual196FiveNineEightUniqueEarlierSixCore"]));
 check("audit sole current import",same(a.match(/^import .+$/gm),["import Actual196FiveNineEightSeventhColumnRestrictionCore"]));
 check("strict source/audit options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 16000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&a.includes(x)));
 check("no proof bypass",!(/\b(sorry|admit|native_decide|unsafe)\b|^axiom /m.test(R.strip(s))));
 check("no frontier search in proof",!s.includes("prefixPredecessors")&&!s.includes("prefixFrontier")&&!s.includes("#eval"));
 for(const[name,v]of Object.entries(I))check("whole input "+name,same(H.fingerprint(v.body),v.pin));
 return{schema:"p196-seventh-column-author-checks-v1",checks:c,count:c.length,complete_type:H.fingerprint(JSON.stringify(norm(all(sd)))),public_inputs:10,full_inputs:10,outputs_each:2,scalar_cells:{visited:152,applicable:64},old_suites:0,native:0,proof_inverse_searches:0};
}

function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],scalar=[];
 const nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,scalar};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(label,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(label+" "+k,p[k]===a.pin[k]);}
 for(const [k,v]of Object.entries(O))exact("output "+k,v);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 exact("Foundation",I.foundation);exact("canonical uniqueness",I.uniqueness.source);
 exact("old failure record",I.failureProvenance);
 for(const [k,v]of Object.entries(I.audits))exact("retained audit "+k,v);
 const source=O.source.raw,audit=O.audit.raw;
 const publics=I.endpoints.map(e=>P.decl(source,"theorem "+e.name));
 for(let i=0;i<publics.length;i++){
  const d=publics[i],e=I.endpoints[i];
  check("public "+i+" exact ordered binders",d.names.join(",")===e.arguments.join(","));
  bind("public "+i+" exact header",d.header,e.header);
  bind("public "+i+" exact proof",d.body,i===0?I.pieces.prefixProof:I.pieces.globalProof);
  check("source axiom query "+i,source.includes("#print axioms "+e.name));
  check("audit axiom query "+i,audit.includes("#print axioms "+I.namespace+"."+e.name));
 }
 check("public arities10 and8",publics[0].names.length===10&&publics[1].names.length===8);
 bind("global original-domain8",publics[1].domain,"(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)");
 check("no selected-seed premise or invocation",!/\b(?:Original24Inputs|SeedSelected|FutureGuardEntry|selected_seed_return_binding)\b/.test(publics[1].header+publics[1].body));
 check("no proof escape",!/(^|\n)\s*(?:axiom\s|sorry\b|admit\b|unsafe\b)/.test(source));
 check("no native tactic",!/\b(?:native_decide|run_tac)\b/.test(source));
 check("active namespaces",["DecimalDigits","FoldedDecimal","OverflowCarryNormalization"].every(x=>source.includes(x)));
 function defBody(raw,name){
  const m=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()"));if(m<0)throw Error("definition "+name);
  const a=raw.indexOf(":=",m),e=raw.indexOf("\n\n",a);return raw.slice(a+2,e<0?undefined:e).trim();
 }
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const predecessor=dep("R64 immediate actual predecessor source");
 const full=P.decl(predecessor,"theorem full_leaf_predecessor_refinement");
 const existing=defBody(source,"ExistingHeadRefinement");
 bind("whole R64 conclusion preserved",existing,full.result.replace(/\bL\b/g,"ell"));
 check("complete old17 arity",full.names.length===17);
 const head=dep("R64 complete25 head source");
 check("old25 predicate reused, not copied",!source.includes("def HeadCases")&&source.includes("HeadCases"));
 const history=defBody(source,"EarlierHistory"),historyBody=history.slice(history.indexOf("\n")+1).trim();
 check("history bound to exact earlier paired row",history.startsWith("let u := columnSum p L"));
 const histFields=P.spine(P.prop(historyBody));
 check("eight history fields",histFields.length===8);
 bind("actual T-6 canonical",histFields[0].raw,"Canonical (orbit 196 (t - 6)) p L");
 bind("width29",histFields[1].raw,"29 ≤ L");
 bind("same iter3 width",histFields[2].raw,"(iterPairs u L 3).1 = W");
 bind("bounded G columns only",histFields[3].raw,"∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i");
 for(const [index,k,offset,label]of[[4,1,5,"T-5"],[5,2,4,"T-4"]]){
  const n=histFields[index];check(label+" existential",n.kind==="exists");
  const body=n.body.raw,cut=body.indexOf("∧");
  check(label+" canonical and bounded map",cut>0);
  const actualName="p"+offset;
  bind(label+" exact canonical field",body.slice(0,cut),"Canonical (orbit 196 (t - "+offset+")) "+actualName+" (iterPairs u L "+k+").1");
  bind(label+" exact bounded map",body.slice(cut+1),"∀ i, i < (iterPairs u L "+k+").1 → columnSum "+actualName+" (iterPairs u L "+k+").1 i = (iterPairs u L "+k+").2 i");
 }
 let conditional=histFields[7];
 for(const premise of["columnSum g W 0 = 11","carry u L = 0","carry (T u L) L = 0","carry (R u L) L = 0"]){
  check("conclusion-side earlier condition "+premise,conditional.kind==="arrow");bind("condition "+premise,conditional.left.raw,premise);conditional=conditional.right;
 }
 const cf=P.spine(conditional);check("three conditional residual fields",cf.length===3);
 bind("old residual retained",cf[0].raw,"Remaining (columnSum g W 1)");
 bind("two prefix remains conditional",cf[1].raw,"columnSum g W 1 = 2 → ThreeZeroPrefix u L");
 check("old fourteen residual retained",cf[2].kind==="arrow"&&nf(cf[2].left.raw)===nf("columnSum g W 1=14")&&P.spine(cf[2].right).length===8);
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("call delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e]))e++;
   while(body[e]==="." && /[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 const gb=publics[1].body,pb=publics[0].body;
 const oldCall=args(gb,"full_leaf_predecessor_refinement",17).out;
 I.globalCalls[0].arguments.forEach((a,i)=>bind("old17 operand "+(i+1),oldCall[i],a));
 check("same CommonFrame destructuring",nf(gb).includes(nf("rcases hCommon with ⟨ht,hcan,hfirst,hpal⟩")));
 check("same K3 complete destructuring",nf(gb).includes(nf("rcases hK3 with ⟨hfinal,hlow,hg,hgrow,hlater,hfull,hnine⟩")));
 const representation=P.decl(I.foundation.raw,"theorem iterPairs_representation");
 check("exact representation arity7",representation.names.length===7);
 const declarationAt=I.foundation.raw.indexOf("theorem iterPairs_representation");
 const scopes=I.foundation.raw.slice(0,declarationAt).match(/(?:namespace|end) [^\n]+/g);
 check("representation namespace exact",scopes.at(-1)==="namespace OverflowCarryNormalization");
 let at=0;for(const k of[1,2,3]){
  const call=args(gb,"OverflowCarryNormalization.iterPairs_representation",7,at);at=call.after;
  const expected=["(orbit 196 (t - 6))","p","u","L",String(k),"hp","(fun _ _ => rfl)"];
  expected.forEach((e,i)=>bind("representation"+k+" operand"+i,call.out[i],e));
  check("clock"+k+" exact orbit-add rewrite",nf(gb).includes(nf("show t - 6 + "+k+" = t - "+(6-k)+" by omega")));
 }
 const can=P.decl(I.uniqueness.source.raw,"theorem canonical_columns_agree");
 check("canonical uniqueness exact7",can.names.length===7);
 const ca=args(gb,"DecimalPrefixObstruction.canonical_columns_agree",7).out;
 ["(orbit 196 (t - 3))","p3","g","(iterPairs u L 3).1","W","hp3","hg"].forEach((e,i)=>bind("canonical map operand"+i,ca[i],e));
 check("bounded same-column composition",nf(gb).includes(nf("exact (hm3 i (by omega)).symm.trans (hSame i (by omega))")));
 check("no total tails equality",!/\b(?:funext|value_injective)\b/.test(gb));
 check("width potential strong enough",110-6+11>4*28);
 scalar.push({name:"width29 contradiction",minimumPotential:115,maximumWidth28Potential:112,strictGap:3});
 const residual=P.decl(dep("existing actual incoming residual"),"theorem numeric_after_one_residual");
 check("existing actual residual arity13",residual.names.length===13);
 const rc=args(gb,"numeric_after_one_residual",13).out;
 ["196","(t - 6)","(by decide)","(by omega)","p","L","hp","(by omega)","hcU","hcT","hcR","hQEleven","hAllowed"].forEach((e,i)=>bind("residual operand"+i,rc[i],e));
 const pc=args(gb,"three_nongrowing_eleven_two_prefix",10).out;
 ["u","L","hu","(by omega)","hcU","hcT","hcR","hQEleven","hQTwo","hQThird"].forEach((e,i)=>bind("new prefix operand"+i,pc[i],e));
 check("forward bound derived from same HeadCases",nf(gb).includes(nf("have hThird := hExisting.2.1 hE.1 hE.2")));
 check("second coefficient derived in global domain",nf(gb).includes(nf("have hE : columnSum e ell 0 = 2 ∧ columnSum e ell 1 = 4")));
 const support=dep("three-NG same-word physical support");
 for(const name of["outer_chain","second_column_data","third_column_data"]){
  const ds=P.decl(support,"theorem "+name);check(name+" arity8",ds.names.length===8);
  const call=args(pb,name,8).out;
  ["u","L","hu","hL","hcU","hcT","hcR","hQ0"].forEach((e,i)=>bind(name+" operand"+i,call[i],e));
 }
 const scalarSource=dep("existing12 scalar support classification");
 const supportBody=defBody(scalarSource,"Support");
 const rows=[...supportBody.matchAll(/a = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ z = (\d+) ∧ h = (\d+) ∧ k = (\d+) ∧ j = (\d+)/g)].map(m=>m.slice(1).map(Number));
 check("retained12 scalar rows read literally",rows.length===12);
 const selected=rows.filter(r=>r[3]===2);check("old-support projection at z2",selected.length===1&&selected[0].join(",")==="7,15,11,2,1,1,0");
 check("old scalar proof is invoked, not rerun",pb.includes("scalar_support_iff")&&!source.includes("finite_forward")&&!source.includes("decide +kernel"));
 check("third data7/15/11 and110 used",source.includes("ThirdData 7 15 11 1 1 0"));
 const prefixFields=P.spine(P.prop(defBody(source,"ThreeZeroPrefix")));check("prefix seven common fields plus two-row disjunction",prefixFields.length===8&&prefixFields[7].kind==="or");
 const thirdCases=[prefixFields[7].left,prefixFields[7].right];
 const expectedThird=[[15,11,3,7,1,0,0],[16,13,7,16,1,0,1]];
 for(let k=0;k<2;k++){
  const fs=P.spine(thirdCases[k]);check("third row"+k+" seven exact fields",fs.length===7);
  const terms=["u 2","T u L 2","R u L 2","Q u L 2","carry u (L - 3)","carry (T u L) (L - 3)","carry (R u L) (L - 3)"];
  terms.forEach((term,i)=>bind("third row"+k+" field"+i,fs[i].raw,term+" = "+expectedThird[k][i]));
 }
 function flattenOr(n){return n.kind==="or"?[...flattenOr(n.left),...flattenOr(n.right)]:[n];}
 const outerCases=flattenOr(P.prop(defBody(source,"EarlierOuterCases")));
 check("six outer histories",outerCases.length===6);
 for(let k=0;k<6;k++){
  const row=I.outerCases[k],fs=P.spine(outerCases[k]);
  check("outer row"+k+" seven fields",fs.length===7);
  ["h","k","j"].forEach((v,i)=>bind("outer row"+k+" clock"+i,fs[i].raw,v+" = "+row.clock[i]));
  ["a","b","c"].forEach((v,i)=>bind("outer row"+k+" coefficient"+i,fs[i+3].raw,v+" = "+row.heads[i]));
  bind("outer row"+k+" final head",fs[6].raw,row.G0.length===2?"g=10 ∨ g=11":"g=10");
 }
 function outer(a,h){const c=Math.floor((a+h)/10),low=Math.floor(a/10);return{c,b:c===0?2*a+h-20*low:a+1-10*low};}
 function stepRelation(a,b,c){return(c===0&&a<=9&&(b===2*a||b===2*a+1))||(c===1&&a===9&&b===10)||(c===1&&a>=10&&a<=18&&b+9===a);}
 let outerAssignments=0;
 for(let a=0;a<=18;a++)for(let h=0;h<=1;h++){
  const {b,c}=outer(a,h);check("new bounded outer identity "+a+"/"+h,stepRelation(a,b,c));outerAssignments++;
 }
 let historyAssignments=0,matchingHistories=0;const patterns=new Set();
 for(let a=0;a<=18;a++)for(let h=0;h<=1;h++)for(let k=0;k<=1;k++)for(let j=0;j<=1;j++){
  historyAssignments++;const x=outer(a,h),y=outer(x.b,k),z=outer(y.b,j);if(z.b!==10&&z.b!==11)continue;
  matchingHistories++;const row=I.outerCases.find(r=>r.heads.join(",")===[a,x.b,y.b].join(",")&&r.clock.join(",")===[x.c,y.c,z.c].join(",")&&r.G0.includes(z.b));
  check("new three-step head implication "+a+"/"+h+"/"+k+"/"+j,!!row);
  patterns.add([a,x.b,y.b,x.c,y.c,z.c].join(","));
 }
 check("all six necessary patterns represented",patterns.size===6);
 scalar.push({name:"new outer-step contract",assignments:outerAssignments,domain:"coefficient0..18, actual high bit0/1; no old head/census/orbit enumeration"});
 scalar.push({name:"new three-outer-step implication",assignments:historyAssignments,matchingAssignments:matchingHistories,patterns:[...patterns],status:"scalar necessity only; no actual realization claim"});
 let thirdAssignments=0,thirdMatches=[];
 for(let x=0;x<=18;x++)for(let hn=0;hn<=1;hn++)for(let kn=0;kn<=1;kn++)for(let jn=0;jn<=1;jn++){
  thirdAssignments++;
  const y=x%10+(x+hn)%10,v=(y+1)%10+(y+kn)%10,z=(v+1)%10+(v+jn)%10;
  if(Math.floor((x+hn)/10)!==1||Math.floor((y+kn)/10)!==1||Math.floor((v+jn)/10)!==0||(z!==7&&z!==16))continue;
  const row=[x,y,v,z,hn,kn,jn];thirdMatches.push(row);
  check("new third projection "+row.join("/"),expectedThird.some(r=>r.join(",")===row.join(",")));
  check("new third affine x/y "+x,y+20===2*x+hn);
  check("new third affine y/v "+y,v+19===2*y+kn);
  check("new third affine v/z "+v,z===2*v+1+jn);
 }
 check("exact two third-projection rows",thirdMatches.length===2&&expectedThird.every(r=>thirdMatches.some(s=>r.join(",")===s.join(","))));
 scalar.push({name:"new conditional third-column projection",assignments:thirdAssignments,rows:thirdMatches,boundsSource:"ThirdData coefficient<=18 and three binary reflected carries",old12ClassificationReplayed:false});
 let from=0;
 for(let i=0;i<I.endpoints.length;i++){
  const at=audit.indexOf("example",from);check("audit example"+i+" exists",at>=0);
  const a=P.decl(audit,"example",at);from=audit.indexOf("#print axioms",at)+1;
  bind("audit"+i+" whole domain",a.domain,publics[i].domain);bind("audit"+i+" whole result",a.result,publics[i].result);
  const call=args(a.body,I.namespace+"."+I.endpoints[i].name,I.endpoints[i].arguments.length).out;
  call.forEach((s,k)=>bind("audit"+i+" operand"+k,s,I.endpoints[i].arguments[k]));
 }
 const failure=JSON.parse(I.failureProvenance.raw);
 check("three native failures retained",failure.observations.length===3&&failure.hotspot_identified===false);
 check("third native failure no objects",failure.observations[2].new_objects===0&&failure.observations[2].completed_targets===0);
 const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw),sc=JSON.parse(O.scope.raw);
 check("source-only qualified metadata",md.status===I.status&&md.execution.native===0);
 check("explicit unproved selected seed",sc.notEstablished.includes("SeedSelected t"));
 check("full branch complements retained",ld.retainedComplements.length===7&&ld.selectedSeedPremise===false);
 check("one build, no old replay",md.execution.sourceBuilds===1&&md.execution.oldClassificationsReplayed===0);
 return{schema:"k3-earlier-history-residual-author-report-v1",status:"PASS_SOURCE_COMPOSITION_AND_NEW_SCALAR_CONTRACTS_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,publicArities:[10,8],auditArguments:18,results:checks,bindings,newScalarContracts:scalar,sourceBuilds:1,authorComparisons:4,successfulComparisons:1,failedReaderComparisons:3,oldClassificationsReplayed:0,numericalOrbitQueries:0,native:0,dependencyNativeFailuresRetained:true,sourceCorrections:0,auditCorrections:0,prebuildNamespaceCorrection:I.prebuildCorrections,qualifications:I.qualifications};
}
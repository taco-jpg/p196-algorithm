function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],scalar=[];
 const nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,scalar};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(label,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(label+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 exact("Foundation",I.foundation);exact("parent audit",I.parentAudit);exact("old failure history",I.failureProvenance);
 const source=O.source.raw,audit=O.audit.raw;
 const ds=I.endpoints.map(e=>P.decl(source,"theorem "+e.name));
 for(let n=0;n<ds.length;n++){const d=ds[n],e=I.endpoints[n];bind("public"+n+" header",d.header,e.header);bind("public"+n+" proof",d.body,n===0?I.pieces.physicalProof:I.pieces.globalProof);check("public"+n+" ordered arguments",d.names.join(",")===e.arguments.join(","));check("source axiom query"+n,source.includes("#print axioms "+e.name));check("audit axiom query"+n,audit.includes("#print axioms "+I.namespace+"."+e.name));}
 check("complete public10/8",ds[0].names.length===10&&ds[1].names.length===8);
 bind("same global domain",ds[1].domain,"(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)");
 check("no selected seed premise or proof escape",!/\b(?:Original24Inputs|SeedSelected|FutureGuardEntry|sorry|admit|native_decide|run_tac)\b/.test(ds[1].header+ds[1].body));
 check("namespaces explicit",["DecimalDigits","FoldedDecimal","OverflowCarryNormalization"].every(n=>source.includes(n)));
 function defBody(raw,name){const a=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()"));if(a<0)throw Error("def "+name);const b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);return raw.slice(b+2,e<0?undefined:e).trim();}
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const parent=dep("selected global earlier-history parent");
 const parentD=P.decl(parent,"theorem global_not_nine_earlier_history");
 bind("global old domain reused",ds[1].domain,parentD.domain);
 check("old full result retained on same witnesses",nf(ds[1].body).includes(nf("refine ⟨hExisting, p, L, hHistory, ?_⟩")));
 check("no new canonical witness selected",!/\b(?:canonical_exists|iterPairs_representation|canonical_columns_agree|orbit_add)\b/.test(ds[1].body));
 const result=P.prop(ds[1].result);
 check("same first old result",result.kind==="and");bind("old existing head result",result.left.raw,"ExistingHeadRefinement t ell W d e g");
 check("same p/L existential",result.right.kind==="exists");
 const ex=P.prop(result.right.body.raw);
 check("same earlier history retained",ex.kind==="and");bind("same history",ex.left.raw,"EarlierHistory t W g p L");
 let condition=ex.right;
 for(const p of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("conditional inlet "+p,condition.kind==="arrow");bind("condition "+p,condition.left.raw,p);condition=condition.right;}
 const ends=P.spine(condition);check("two exact new conclusion fields",ends.length===2);bind("physical continuation retained",ends[0].raw,"FifteenContinuation (columnSum p L) L");bind("fourteen stays conditional",ends[1].raw,"columnSum p L 3=14 → columnSum p L 4≤1");
 function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
 const fourth=ors(P.prop(defBody(source,"FourthCases")));check("four fourth-column alternatives",fourth.length===4);
 const expected=[
 ["x=9","l=0","h=1","y=0","z=1+k","w=2+2*k+j"],
 ["x=10","l=0","y=1+h","z=3+2*h+k","w=6+4*h+2*k+j"],
 ["x=11","l=0","y=3+h","z=7+2*h+k","w=14+4*h+2*k+j","h=1 → k=0 ∧ j=0"],
 ["x=14","l=1","y=9","z=9","w=18","h=0","k=0","j=0"]];
 for(let r=0;r<4;r++){const fs=P.spine(fourth[r]);check("row"+r+" field count",fs.length===expected[r].length);fs.forEach((f,k)=>bind("row"+r+" field"+k,f.raw,expected[r][k]));}
 const follow=P.spine(P.prop(defBody(source,"FifteenContinuation")));check("four physical continuation fields",follow.length===4);
 bind("next U lower one",follow[0].raw,"carry u 4=1");bind("next R lower zero",follow[1].raw,"carry (R u L) 4=0");
 bind("fourth same row/carries",follow[2].raw,"FourthCases (u 3) (T u L 3) (R u L 3) (Q u L 3) (carry (T u L) 4) (carry u (L-4)) (carry (T u L) (L-4)) (carry (R u L) (L-4))");
 check("fifth only conditional",follow[3].kind==="arrow");bind("fifth antecedent",follow[3].left.raw,"u 3=14");
 const fifth=follow[3].right;check("fifth keeps small and both wrap cases",fifth.kind==="or");bind("fifth small",fifth.left.raw,"u 4≤1");
 const ff=P.spine(fifth.right), ef=["u 4=4 ∨ u 4=9","T u L 4=9","R u L 4=9","Q u L 4=18","carry u (L-5)=0","carry (T u L) (L-5)=0","carry (R u L) (L-5)=0"];
 check("seven correlated fifth fields",ff.length===ef.length);ff.forEach((f,k)=>bind("fifth field"+k,f.raw,ef[k]));
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("call delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩".includes(body[e]))e++;
   while(body[e]==="." && /[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 const pb=ds[0].body,gb=ds[1].body,fb=P.decl(source,"private theorem adjacent_eighteens_grow").body;
 for(const e of I.physicalCalls){const a=args(pb,e.theorem,e.arguments.length).out;e.arguments.forEach((v,k)=>bind(e.theorem+" operand"+k,a[k],v));}
 for(const e of I.globalCalls){const a=args(gb,e.theorem,e.arguments.length).out;e.arguments.forEach((v,k)=>bind(e.theorem+" operand"+k,a[k],v));}
 const support=P.decl(dep("physical outer support"),"theorem outer_chain");check("outer-chain exact8",support.names.length===8);
 check("old third prefix reused",pb.includes("rcases hPrefix")&&!source.includes("ThirdData")&&!source.includes("scalar_support_iff"));
 check("fifteen selected by literal old case",nf(pb).includes(nf("rcases hEither with hA | hB"))&&nf(pb).includes(nf("have hSixteen := hB.1")));
 const transition=P.decl(I.foundation.raw,"theorem folded_carry_transition"),emission=P.decl(I.foundation.raw,"theorem folded_emission_no_overflow"),bounded=P.decl(I.foundation.raw,"theorem carry_bounded"),grow=P.decl(I.foundation.raw,"theorem next_column_overflow_interior");
 check("Foundation exact helper arities",transition.names.length===5&&emission.names.length===6&&bounded.names.length===3&&nf(bounded.result)===nf("∀ i, i ≤ L → carry q i ≤ 1")&&grow.names.length===7);
 let at=0;
 for(const i of[3,4])for(const [q,adm]of[["u","hu"],["(T u L)","hT"],["(R u L)","hR"]]){const a=args(pb,"folded_carry_transition",5,at);at=a.after;[q,"L",String(i),"hi"+i,adm+".2.2.2.1"].forEach((v,k)=>bind("transition"+i+"/"+q+"/"+k,a.out[k],v));}
 at=0;for(const i of[3,4])for(const [q,adm,hc]of[["u","hu","hcU"],["(T u L)","hT","hcT"],["(R u L)","hR","hcR"]]){const a=args(pb,"folded_emission_no_overflow",6,at);at=a.after;[q,"L",String(i),"hi"+i,adm+".2.2.2.1",hc].forEach((v,k)=>bind("emission"+i+"/"+q+"/"+k,a.out[k],v));}
 at=0;for(const [q,adm,index]of[["u","hu",4],["(T u L)","hT",4],["(R u L)","hR",4],["u","hu",4],["u","hu",5],["(T u L)","hT",5],["(R u L)","hR",5]]){const a=args(pb,"carry_bounded",5,at);at=a.after;[q,"L",adm+".2.2.1","(L - "+index+")","(by omega)"].forEach((v,k)=>bind("physical bit bound"+at+"/"+k,a.out[k],v));}
 for(const [q,h]of[["u","hu"],["(T u L)","hT"]]){const a=args(pb,"NormalizationBridge.admissible_next",3,q==="u"?0:pb.indexOf("NormalizationBridge.admissible_next")+1).out;[q,"L",h].forEach((v,k)=>bind("same next admissibility "+q+"/"+k,a[k],v));}
 for(const i of[3,4])check("exact reflected index"+i,nf(pb).includes(nf("have hidx"+i+" : L - 1 - "+i+" = L - "+(i+1)+" := by omega")));
 for(const term of["hUl2 : carry u 2 = 0","hTl2 : carry (T u L) 2 = 1","hRl2 : carry (R u L) 2 = 1","hUl3 : carry u 3 = 1","hTl3 : carry (T u L) 3 = 1","hRl3 : carry (R u L) 3 = 0"])check("derived previous lower "+term,nf(pb).includes(nf(term)));
 const d14=fourth[3];
 for(const [path,want]of[[[2,1],"l=1"],[[2,2,2,2,2,1],"h=0"],[[2,2,2,2,2,2,1],"k=0"],[[2,2,2,2,2,2,2],"j=0"],[[2,2,2,2,1],"w=18"]])bind("fourteen projection"+path.join(""),P.project(d14,path).raw,want);
 bind("large fifth Q4 projection",P.project(fifth.right,[2,2,2,1]).raw,"Q u L 4=18");
 check("same hHistory consumed",nf(gb).includes(nf("rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩")));
 check("history width>=29 retained",defBody(parent,"EarlierHistory").includes("29 ≤ L"));
 check("only bounded G map",nf(gb).includes(nf("have hQMap : ∀ i, i < L → Q u L i = columnSum g W i")));
 check("three NG definitional width normalization",nf(gb).includes(nf("simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]")));
 check("same parent prefix projection",nf(gb).includes(nf("(hTail hEleven hcU hcT hcR).2.1 hTwo")));
 const canon=P.decl(I.foundation.raw,"theorem canonical_admissible");check("canonical admissibility full4",canon.names.length===4);
 at=0;for(const row of[["(orbit 196 (t - 6))","p","L","hp"],["(orbit 196 (t - 3))","g","W","hg"]]){const a=args(gb,"NormalizationBridge.canonical_admissible",4,at);at=a.after;row.forEach((v,k)=>bind("canonical same row"+at+"/"+k,a.out[k],v));}
 const gargs=args(fb,"next_column_overflow_interior",7).out;["q","L","4","(by decide)","(by omega)","hq.2.2.2.1","hGrow"].forEach((v,k)=>bind("future growth operand"+k,gargs[k],v));
 for(const index of[4,3]){const a=args(fb,"folded_carry_transition",5,index===4?0:fb.indexOf("folded_carry_transition")+1).out;["q","L",String(index),"(by omega)","hq.2.2.2.1"].forEach((v,k)=>bind("future reflected"+index+"/"+k,a[k],v));}
 check("literal earlier-fourteen grows E18",nf(gb).includes(nf("have hE4 : columnSum e ell 4 = 18 := hIncoming.symm.trans hEmit")));
 const tp=P.prop(defBody(dep("ProfiledFrontier ThreeProfile"),"ThreeProfile"));check("existing every-index profile",tp.kind==="forall"&&tp.body.kind==="arrow");const guards=P.spine(tp.body.right);check("existing six profile fields",guards.length===6);bind("existing literal forbidden18",guards[5].raw,"columnSum e L i ≠ 18");
 bind("exact guard projection",P.project(tp.body.right,[2,2,2,2,2]).raw,"columnSum e L i ≠ 18");
 check("guard derived by SAME hfull",nf(gb).includes(nf("hfull.previous.original.entry.full.profiled.three (by rfl) 4 (by omega)")));
 check("no new current/later guard argument",!/\b(?:hGuard|hPalNext|hE4Small)\b/.test(ds[0].header+ds[1].header));
 function fourthOK(x,y,z,w,l,h,k,j){
 return(x===9&&l===0&&h===1&&y===0&&z===1+k&&w===2+2*k+j)||
 (x===10&&l===0&&y===1+h&&z===3+2*h+k&&w===6+4*h+2*k+j)||
 (x===11&&l===0&&y===3+h&&z===7+2*h+k&&w===14+4*h+2*k+j&&(h!==1||(k===0&&j===0)))||
 (x===14&&l===1&&y===9&&z===9&&w===18&&h===0&&k===0&&j===0);
 }
 let c4=0,c5=0;const r4=[],r5=[];
 for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)for(let k=0;k<=1;k++)for(let j=0;j<=1;j++){
  c4++;const y=(x+1)%10+(x+h)%10,z=(y+1)%10+(y+k)%10,w=z%10+(z+j)%10,l=Math.floor((y+1)/10);
  if(Math.floor((x+h)/10)===1&&Math.floor((y+k)/10)===0&&Math.floor((z+j)/10)===0){
   const row=[x,y,z,w,l,h,k,j];r4.push(row);check("NEW fourth scalar "+row.join("/"),fourthOK(...row));
   check("fourth linear x/y "+row.join("/"),y+19===2*x+h);check("fourth R-low zero "+row.join("/"),z<=9);
  }
  c5++;if(Math.floor((x+h)/10)===0&&Math.floor((y+k)/10)===0&&Math.floor((z+j)/10)===0){
   const row=[x,y,z,w,h,k,j];r5.push(row);check("NEW fifth scalar "+row.join("/"),x<=1||((x===4||x===9)&&y===9&&z===9&&w===18&&h===0&&k===0&&j===0));
  }
 }
 check("all four fourth coefficients preserved",JSON.stringify([...new Set(r4.map(r=>r[0]))].sort((a,b)=>a-b))==="[9,10,11,14]");
 check("fifth exact coefficient set",JSON.stringify([...new Set(r5.map(r=>r[0]))].sort((a,b)=>a-b))==="[0,1,4,9]");
 scalar.push({name:"NEW column3 three-NG scalar contract",assignments:c4,matching:r4.length,rows:r4,oldThirdClassificationReplayed:false});
 scalar.push({name:"NEW conditional column4 scalar contract",assignments:c5,matching:r5.length,rows:r5,independentFollowingBitsRetained:true});
 let future=0;for(let low3=0;low3<=1;low3++)for(let back5=0;back5<=1;back5++){future++;const low4=Math.floor((18+low3)/10),low5=Math.floor((18+low4)/10),back4=Math.floor((18+back5)/10),back3=Math.floor((18+back4)/10),out=18+18+low4+back4-10*(low5+back3);check("adjacent18 growth identity "+low3+"/"+back5,out===18);}
 scalar.push({name:"NEW adjacent18 growth balance",assignments:future,output:18});
 for(const[lo,index]of[[5,3],[5,4],[29,4]]){check("strict local room "+lo+"/"+index,lo>index);check("reflected index equality "+lo+"/"+index,lo-1-index===lo-(index+1));}
 let pos=0;for(let n=0;n<I.endpoints.length;n++){const at=audit.indexOf("example",pos),a=P.decl(audit,"example",at);pos=audit.indexOf("#print axioms",at)+1;bind("audit"+n+" full domain",a.domain,ds[n].domain);bind("audit"+n+" full conclusion",a.result,ds[n].result);const aa=args(a.body,I.namespace+"."+I.endpoints[n].name,I.endpoints[n].arguments.length).out;I.endpoints[n].arguments.forEach((v,k)=>bind("audit"+n+" operand"+k,aa[k],v));}
 const metadata=JSON.parse(O.metadata.raw);check("one source build/no native",metadata.sourceBuilds===1&&metadata.native===0);check("all old native failures retained",I.qualifications.oldHeadNativeFailures.length===3);check("U16 ownership kept separate",I.qualifications.U16OwnedByRoot===true);
 return{schema:"u15-fourth-fifth-author-v1",status:"PASS_SOURCE_COMPOSITION_AND_NEW_SCALAR_CONTRACTS_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,publicArities:[10,8],auditArguments:18,results:checks,bindings,newScalarContracts:scalar,sourceBuilds:1,authorComparisons:3,successfulComparisons:1,failedReaderComparisons:2,oldClassificationReplay:0,numericalOrbitQueries:0,native:0,qualifications:I.qualifications,scope:"New fourth/fifth scalar contracts and exact global composition only. No old head/third/census proof replay or selected-seed claim."};
}
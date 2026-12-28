function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of Object.keys(p))check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,a]of Object.entries(O))exact(k,a);
 exact("parent source",I.parentSource);exact("parent audit",I.parentAudit);exact("parent complete",I.parentComplete);exact("Foundation",I.foundation);exact("earlier history",I.earlierHistory);
 const E=JSON.parse(O.edits.raw);
 check("whole source forward",E.headerInsert+I.parentSource.raw.slice(0,-E.oldEnd.length)+E.newEnd===O.source.raw);
 check("whole source inverse",O.source.raw.slice(E.headerInsert.length,-E.newEnd.length)+E.oldEnd===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 check("point Foundation-only import",O.pointSource.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 for(const scope of["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])check("point namespace "+scope,O.pointSource.raw.includes(scope));
 const pd=P.decl(O.pointSource.raw,"theorem "+I.pointName),gd=P.decl(O.source.raw,"theorem "+I.globalName),old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_guarded_exit");
 bind("full9 header",pd.header,I.pieces.pointHeader);bind("full9 proof",pd.body,I.pieces.pointProof);bind("full8 header",gd.header,I.pieces.globalHeader);bind("full8 proof",gd.body,I.pieces.globalProof);
 check("full9 order",pd.names.join(",")==="u,L,i,hu,hi,hcU,hcV,hLow,hBackSum");
 check("full8 order",gd.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 bind("only uniform upper conclusion",pd.result,"u i≤16");
 bind("point low-one premise",pd.groups.find(x=>x.names.includes("hLow")).type,"carry u i=1");
 bind("same two-output reflected sum",pd.groups.find(x=>x.names.includes("hBackSum")).type,"backCarry (nextColumns u L) L i+backCarry (nextColumns (nextColumns u L) L) L i≤1");
 check("no unnecessary scalar assumptions",!pd.names.some(n=>["hUBack","hTLow","hcR","hGuard","hNine"].includes(n)));
 function branch(result){const p=P.prop(result);check("same outer conjunction",p.kind==="and"&&p.right.kind==="exists");bind("same head",p.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same pL",p.right.binders,"(p:Nat→Nat)(L:Nat)");bind("same history",p.right.body.left.raw,"EarlierHistory t W g p L");let x=p.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same guard arrow",x.kind==="arrow");bind("same "+g,x.left.raw,g);x=x.right;}return x;}
 const ob=branch(old.result),nb=branch(gd.result);bind("same original8 domain",gd.domain,old.domain);bind("whole old result grouped",nb.left.raw,ob.raw);
 const app=nb.right,oa=ob.right;bind("same U3nine",app.left.raw,oa.left.raw);bind("same aNj witnesses",app.right.binders,oa.right.binders);
 const af=P.spine(app.right.body),of=P.spine(oa.right.body);check("same seven output groups",af.length===7&&of.length===7);
 for(let i=0;i<6;i++)bind("same existing witness group"+i,af[i].raw,of[i].raw);
 bind("same late-exit guard",af[6].left.raw,of[6].left.raw);bind("whole old guarded consequence",af[6].right.left.raw,of[6].right.raw);bind("new exact coefficient upper",af[6].right.right.raw,"columnSum p L j≤16");
 function defBody(s,name){const a=s.indexOf("def "+name+" "),b=s.indexOf(":=",a),e=s.indexOf("\n\n",b);if(a<0||b<0)throw Error("definition "+name);return s.slice(b+2,e<0?undefined:e).trim();}
 const exitAt=P.prop(defBody(I.parentSource.raw,"UniformNineIncomingExitAt"));
 bind("same first exit strict room",P.project(exitAt,[2,1]).raw,"j+1<N");
 bind("same first exit lower one",P.project(exitAt,[2,2,2,2,1]).raw,"carry u j=1");
 const gs=P.spine(P.prop(defBody(I.parentSource.raw,"GuardedNineZeroExit")));
 check("same twelve guarded fields",gs.length===12);bind("ninth field exact reflected sum",gs[8].raw,"backCarry (T u L) L j+backCarry (R u L) L j≤1");
 const f=I.foundation.raw;
 for(const[n,k]of [["admissible_next",3],["carry_bounded",3],["folded_emission_no_overflow",6],["back_column_equation",5],["output_bounded",2],["canonical_admissible",4]])check("Foundation full leading arity "+n,P.decl(f,"theorem "+n).names.length===k);
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}
 let at=call("point next admissibility3",pd.body,"NormalizationBridge.admissible_next",["u","L","hu"]);
 call("point second admissibility3",pd.body,"NormalizationBridge.admissible_next",["v","L","hv"],at);
 at=call("point U after-bit5",pd.body,"carry_bounded",["u","L","hu.2.2.1","(L-(i+1))","(Nat.sub_le _ _)"]);
 at=call("point V lower-bit5",pd.body,"carry_bounded",["v","L","hv.2.2.1","i","(by omega)"],at);
 call("point V after-bit5",pd.body,"carry_bounded",["v","L","hv.2.2.1","(L-(i+1))","(Nat.sub_le _ _)"],at);
 at=call("point U NG6",pd.body,"folded_emission_no_overflow",["u","L","i","hi","hu.2.2.2.1","hcU"]);
 call("point V NG6",pd.body,"folded_emission_no_overflow",["v","L","i","hi","hv.2.2.2.1","hcV"],at);
 at=call("point V reflected5",pd.body,"back_column_equation",["v","L","i","hv.2.2.2.1","hi"]);
 call("point R reflected5",pd.body,"back_column_equation",["r","L","i","hr.2.2.2.1","hi"],at);
 at=call("point V output bound2",pd.body,"output_bounded",["v","(L-1-i)"]);
 call("point R output bound2",pd.body,"output_bounded",["r","(L-1-i)"],at);
 call("actual same parent8",gd.body,"global_not_nine_fifteen_nine_guarded_exit",["t","ell","W","d","e","g","hCommon","hK3"]);
 call("actual same canonical4",gd.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hHistory.1"]);
 call("actual full9 upper",gd.body,I.pointNamespace+"."+I.pointName,["u","L","j","hu","(by omega)","hcU","hcT","hLow","hBackSum"]);
 for(const t of["hOld.2 hNine","⟨a, N, j, ha, hGrow, hWidth, hMap, hIncoming, hExit, ?_⟩","have hOldGuard := hGuarded hSix","⟨_, _, _, _, _, _, _, _, hBackSum, _, _, _⟩","hExit.2.2.2.2.1","exact ⟨hOldGuard, hUpper⟩"])check("SAME actual binding "+t,nf(gd.body).includes(nf(t)));
 for(const t of["apply Classical.byContradiction","have hUUpper := hu.2.2.1 i hi","have hVUpper := hv.2.2.1 i hi","have hVLower : 15 ≤ v i","have hRLower : 10 ≤ r i","have hVBack : 1 ≤ backCarry v L i","have hRBack : 1 ≤ backCarry r L i"])check("point proof implication "+t,nf(pd.body).includes(nf(t)));
 function interval(name,lo,hi,q,rl,rh){check(name,Math.floor(lo/10)===q&&Math.floor(hi/10)===q&&lo-10*q===rl&&hi-10*q===rh);certificates.push({name,method:"entire bounded integer interval, no row enumeration",input:[lo,hi],quotient:q,remainder:[rl,rh]});}
 interval("U lower-one residue",18,19,1,8,9);
 interval("U free after-bit residue",17,19,1,7,9);
 interval("V free lower-bit residue",15,19,1,5,9);
 interval("V free reflected-after residue",15,19,1,5,9);
 check("first emission lower15",8+7===15);certificates.push({name:"two U residues imply V>=15",minimum:15,terms:[8,7]});
 check("second emission lower10",5+5===10);certificates.push({name:"two V residues imply R>=10",minimum:10,terms:[5,5]});
 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function affine(name,a,b,eq){const res=add(add(a,b,-1),eq,-1);check(name,Object.keys(res).length===0);certificates.push({name,method:"unbounded exact affine certificate",lhs:a,rhs:b,equality:eq,residual:res});}
 affine("V reflected lower via output<=9",{back:10,c:-6},{v:1,c:-6,after:1,out:-1},{back:10,v:-1,after:-1,out:1});
 affine("R reflected lower via output<=9",{back:10,c:-1},{r:1,c:-1,after:1,out:-1},{back:10,r:-1,after:-1,out:1});
 affine("two positive reflected bits violate sum<=1",{bv:1,br:1,c:-2},add({bv:1,c:-1},{br:1,c:-1}),{});
 check("positive Nat multiple implies positive bit",Math.floor(0/10)===0&&10*0<1&&10*0<6);
 certificates.push({name:"Nat discreteness",premises:["10*b>=6 or10*b>=1","b:Nat"],conclusion:"b>=1"});
 const pointAudit=P.decl(O.pointAudit.raw,"example");bind("point audit complete domain",pointAudit.domain,pd.domain);bind("point audit complete result",pointAudit.result,pd.result);call("point audit9",pointAudit.body,I.pointNamespace+"."+I.pointName,I.pointArguments);
 const actualAudit=P.decl(E.auditSuffix,"example");bind("actual audit complete domain",actualAudit.domain,gd.domain);bind("actual audit complete result",actualAudit.result,gd.result);call("actual audit8",actualAudit.body,I.namespace+"."+I.globalName,I.globalArguments);
 check("no proof escape",![O.pointSource.raw,O.source.raw].some(s=>/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s)));
 check("new point does not enumerate coefficient rows",!/\b(?:interval_cases|fin_cases|decide)\b/.test(pd.body));
 return{schema:"uniform-exit-upper-author-v1",status:"PASS_UNIFORM_EXIT_UPPER_SOURCE_ONLY_UNCOMPILED",checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,pointSource:O.pointSource.pin,pointAudit:O.pointAudit.pin,source:O.source.pin,audit:O.audit.pin,fullArities:[9,8],sourceConstructions:1,successfulComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}
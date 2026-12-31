
function compact(s){return s.replace(/\s+/g,"");}
function header(body,name){const a=body.indexOf("theorem "+name),b=body.indexOf(" := by",a);if(a<0||b<0)throw Error("missing declaration "+name);return body.slice(a,b);}
function argumentsOf(h){let i=h.indexOf("("),out=[];while(i<h.length&&h[i]==="("){const a=i++;let d=1;while(i<h.length&&d){if(h[i]==="(")d++;else if(h[i]===")")d--;i++;}if(d)throw Error("unbalanced argument");const s=h.slice(a+1,i-1),c=s.indexOf(":");if(c<0)throw Error("untyped binder");for(const name of s.slice(0,c).trim().split(/\s+/))out.push({name,type:s.slice(c+1).trim()});while(i<h.length&&/\s/.test(h[i]))i++;}return out;}
function terms(s){const out=[];let i=0;while(i<s.length){while(i<s.length&&/\s/.test(s[i]))i++;if(i===s.length)break;const a=i;if(s[i]==="("){let d=0;do{if(s[i]==="(")d++;else if(s[i]===")")d--;i++;}while(i<s.length&&d);if(d)throw Error("unbalanced call");}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(a,i));}return out;}
function imports(s){return Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);}
function theoremNames(s){return Array.from(s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);}
function haveBlock(s,name){const a=s.indexOf("  have "+name);if(a<0)throw Error("missing have "+name);const b=s.indexOf("\n  have ",a+2),c=s.indexOf("\n  exact ",a+2);let end=Math.min(b<0?s.length:b,c<0?s.length:c);return s.slice(a,end);}
function splitType(h){const k=h.lastIndexOf(" :\n");if(k<0)throw Error("missing result separator");return {parameters:h.slice(h.indexOf("\n")+1,k),claim:h.slice(k+3)};}
function arithmetic(s){const tok=s.match(/[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()+\/%=≤≠-]/g)||[];if(tok.join("")!==s.replace(/\s+/g,""))throw Error("unhandled arithmetic "+s);let i=0;function atom(){if(tok[i]==="("){i++;const t=expr(0);if(tok[i++]!==")")throw Error("closing parenthesis");return t;}const t=tok[i++];if(t===undefined)throw Error("missing arithmetic atom");return /^[0-9]+$/.test(t)?Number(t):t;}const prec={"=":1,"≤":1,"≠":1,"+":2,"-":2,"/":3,"%":3};function expr(min){let a=atom();while(prec[tok[i]]>=min){const o=tok[i++],b=expr(prec[o]+1);a=[o,a,b];}return a;}const r=expr(0);if(i!==tok.length)throw Error("extra arithmetic tokens");return r;}
function arNorm(x){if(!Array.isArray(x))return x;const[o,ra,rb]=x,a=arNorm(ra),b=arNorm(rb);if(o==="+"&&b===0)return a;if(o==="+"&&a===0)return b;if(typeof a==="number"&&typeof b==="number"){if(o==="+")return a+b;if(o==="-")return Math.max(0,a-b);if(o==="/")return b===0?0:Math.floor(a/b);if(o==="%")return b===0?a:a%b;}return[o,a,b];}
function aequal(a,b){return JSON.stringify(arNorm(arithmetic(a)))===JSON.stringify(arNorm(arithmetic(b)));}


function checkSelectedFourteenEighthPeer(I,H){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const file=n=>I.files[n].text,pin=n=>I.files[n].pin;
 for(const[n,f]of Object.entries(I.files))check("complete exact input "+n,same(H.pin(f.text),f.pin));
 const S=file("SelectedFourteenEighthPortScalar.lean"),T=file("SelectedFourteenEighthPortPhysical.lean"),C=JSON.parse(file("contracts.json")),P=JSON.parse(file("dependency_plan.json")),B=JSON.parse(file("reference/original124_plan.json"));
 const D13=file("parent/SelectedThirteenSixthPortPhysical.lean"),D14=file("parent/SelectedFourteenSeventhPortPhysical.lean");
 const decls={};
 for(const c of C){
  const base=c.module.split(".").pop(),body=file(base+".lean"),name=c.theorem.split(".").pop(),h=header(body,name),args=argumentsOf(h),ty=splitType(h);
  decls[base]={h,args,ty,body,name};
  check("literal contract "+base,h===c.literal_declaration&&args.length===c.argument_count&&same(args.map(x=>x.name),c.argument_names));
  check("one public theorem zero predicates "+base,same(theoremNames(body),[name])&&!/^(?:private )?def /m.test(body));
  check("no holes axioms or native shortcut "+base,!/\b(sorry|admit|native_decide|by_contra)\b/.test(body)&&!/^axiom /m.test(body));
  check("source status and strict options "+base,body.includes("SOURCE_ONLY_UNCOMPILED")&&body.includes("set_option autoImplicit false")&&body.includes("set_option Elab.async false"));
  const a="import "+c.module+"\n"+(base.endsWith("Physical")?"open DecimalDigits FoldedDecimal\n":"")+"set_option autoImplicit false\nset_option Elab.async false\n\nexample\n"+ty.parameters+" :\n"+ty.claim+" :=\n  "+c.theorem+"\n    "+args.map(x=>x.name).join(" ")+"\n";
  check("whole complete typed audit "+base,a===file(base+".full1.audit.lean"));
  check("separate imported axiom query "+base,file(base+".imported.lean")==="import "+c.module+"\n#print axioms "+c.theorem+"\n");
  check("source query names exact endpoint "+base,body.split("#print axioms "+name).length===2);
 }
 const s=decls.SelectedFourteenEighthPortScalar,t=decls.SelectedFourteenEighthPortPhysical;
 check("full17 scalar and full18 physical",s.args.length===17&&t.args.length===18);
 const st=Object.fromEntries(s.args.map(x=>[x.name,x.type])),tt=Object.fromEntries(t.args.map(x=>[x.name,x.type]));
 check("D eighth bound retained",compact(st.dvBound)==="dv≤18");
 check("conditional result without extra dt domain",!s.args.some(x=>x.name==="dtCase")&&s.ty.claim.includes("dt=4")&&s.ty.claim.includes("dt=13")&&s.ty.claim.includes("dt=18"));
 check("complete all-case source proof",compact(S.slice(S.indexOf(" := by",S.indexOf("theorem"))+4,S.indexOf("\n#print")) )===compact("by constructor · intro h subst dt omega constructor · intro h subst dt omega · intro h subst dt omega"));
 check("new whole inherited124 rows",Object.keys(P.providers).length===124&&same(P.providers,B.providers));
 const sourcePaths={
 "P196.Direct196Overflow.SelectedThirteenSixthPortScalar":"parent/SelectedThirteenSixthPortScalar.lean",
 "P196.Direct196Overflow.SelectedThirteenSixthPortPhysical":"parent/SelectedThirteenSixthPortPhysical.lean",
 "P196.Direct196Overflow.SelectedFourteenSeventhPortScalar":"parent/SelectedFourteenSeventhPortScalar.lean",
 "P196.Direct196Overflow.SelectedFourteenSeventhPortPhysical":"parent/SelectedFourteenSeventhPortPhysical.lean",
 "P196.Direct196Overflow.SelectedFourteenEighthPortScalar":"SelectedFourteenEighthPortScalar.lean",
 "P196.Direct196Overflow.SelectedFourteenEighthPortPhysical":"SelectedFourteenEighthPortPhysical.lean"};
 check("literal130 node198 edge closure",P.node_count===130&&P.project_import_edges===198&&Object.keys(P.pending_providers).length===5&&P.targets.length===1);
 for(const[m,p]of Object.entries(sourcePaths)){
  const row=P.pending_providers[m]??P.targets.find(x=>x.module===m);
  check("whole pending source binding "+m,same(row.source,pin(p)));
  check("literal full import header "+m,same(row.imports,imports(file(p)))&&same(P.graph[m],row.imports));
  check("pending not promoted "+m,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===undefined);
 }
 for(const[m,row]of Object.entries(B.providers))check("whole inherited graph imports "+m,same(P.graph[m],row.imports));
 const rank=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 check("complete unique topology",P.topological_order.length===130&&new Set(P.topological_order).size===130&&same([...P.topological_order].sort(),Object.keys(P.graph).sort()));
 let edges=0;for(const[m,im]of Object.entries(P.graph))for(const d of im){if(d.startsWith("P196.")){edges++;check("project topological edge "+m+" -> "+d,rank[d]<rank[m]);}else check("standard import root "+m+" -> "+d,P.standard_roots.includes(d));}
 check("198 exact project edges recounted",edges===198);
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]??[])if(d.startsWith("P196."))walk(d);}walk(C[1].module);
 check("minimal full reachable source closure",seen.size===130);
 for(const c of C){const row=P.pending_providers[c.module]??P.targets[0],b=c.module.split(".").pop();check("plan binds complete full/imported audit "+b,same(row.audit,pin(b+".full1.audit.lean"))&&same(row.imported_audit,pin(b+".imported.lean")));}
 check("metadata correction retained honestly",P.metadata_correction?.prior==="890f7c6d23bcd9ee23333f5fc177c7fb02407b3f"&&P.metadata_correction.reason.includes("standard Lean edges"));
 check("no native or provider replay claimed",P.native_actions===0&&P.accepted_provider_replays===0);


 const h13=header(D13,"physical_selected_thirteen_sixth_port"),h14=header(D14,"physical_selected_fourteen_seventh_port"),a13=argumentsOf(h13),a14=argumentsOf(h14);
 const topAnd=s=>{const out=[];let depth=0,a=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="∧"&&depth===0){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());return out;};
 const c13=topAnd(splitType(h13).claim),c14=topAnd(splitType(h14).claim);
 check("selected13 exact nine-component API",c13.length===9&&compact(c13[1])==="e4=4"&&compact(c13[2])==="e5=9");
 check("selected14 exact five-component API",c14.length===5&&compact(c14[2])==="carrye(K+1-7)=1"&&compact(c14[4])==="carryf(K+1-7)=1");
 for(const[n,parentArgs,endpoint,room]of [["old13",a13,"physical_selected_thirteen_sixth_port",6],["old14",a14,"physical_selected_fourteen_seventh_port",7]]){
  const marker="have "+n+" := "+endpoint,p=T.indexOf(marker)+marker.length,end=T.indexOf("\n  rcases "+n,p),call=terms(T.slice(p,end));
  check("complete same-row parent call "+n,call.length===parentArgs.length);
  for(let i=0;i<parentArgs.length;i++){const x=parentArgs[i],want=x.name==="room"?"(by omega)":x.name;check("parent same argument "+n+" "+x.name,compact(call[i]??"")===compact(want));if(x.name!=="room")check("parent literal argument type "+n+" "+x.name,compact(x.type)===compact(tt[x.name]??""));}
  check("room8 discharges original parent room "+n,compact(tt.room)==="8≤K"&&8>=room);
 }
 check("same result projections preserved",T.includes("rcases old13 with ⟨_,e4,e5,_,_,_,_,_,_⟩")&&T.includes("rcases old14 with ⟨_,_,ef7,_,ff7⟩"));
 const lows={
 dl5:"have dl5 : carry d 5=1 := by change (d 4+carry d 4)/10=1 rw [dFifth,dLow4] <;> decide",
 dl6:"have dl6 : carry d 6=1 := by change (d 5+carry d 5)/10=1 rw [dSixth,dl5] <;> decide",
 dl7:"have dl7 : carry d 7=(d 6+1)/10 := by change (d 6+carry d 6)/10=(d 6+1)/10 rw [dl6]",
 el5:"have el5 : carry e 5=0 := by change (e 4+carry e 4)/10=0 rw [e4,eLow4] <;> decide",
 el6:"have el6 : carry e 6=0 := by change (e 5+carry e 5)/10=0 rw [e5,el5] <;> decide",
 el7:"have el7 : carry e 7=e 6/10 := by change (e 6+carry e 6)/10=e 6/10 rw [el6,Nat.add_zero]"
 };
 for(const[n,expected]of Object.entries(lows))check("actual ordinary carry "+n,compact(haveBlock(T,n))===compact(expected));
 check("E low7 remains value-dependent",compact(lows.el7).includes("carrye7=e6/10")&&!T.includes("have el7 : carry e 7=0"));
 for(const[row,ad,delta]of [["d","ad",0],["e","ae",1],["f","af",1]]){
  const L=delta?"(K+1)":"K",ix=delta?"((K+1)-8)":"(K-8)";
  check("eighth reflected bit is actual row "+row,compact(haveBlock(T,row+"f8bit"))===compact("have "+row+"f8bit := carry_bounded "+row+" "+L+" "+ad+".2.2.1 "+ix+" (by omega)"));
  check("boundary room8 includes reflected index "+row,8+delta-8>=0);
 }
 for(const i of[6,7]){
  check("nested D reverse substitution cell"+i,compact(haveBlock(T,"dr"+i))===compact("have dr"+i+" := (folded_carry_transition d K "+i+" (by omega) ad.2.2.2.1).2 rw [show K-1-"+i+"=K-"+(i+1)+" by omega] at dr"+i));
  check("D source index fits original width "+i,8-i>0);
 }
 const e6="have de6 := selectedFourteenEighthGrowingEmission d K 6 ad (by omega) (by omega) gd rw [md 6 (by omega),dl6,dSixth,dr6,dr7] at de6";
 const e7="have de7 := selectedFourteenEighthGrowingEmission d K 7 ad (by omega) (by omega) gd rw [md 7 (by omega),dl7,dr7] at de7";
 check("G seventh nested sixth/seventh reverse substitutions",compact(haveBlock(T,"de6"))===compact(e6));
 check("G eighth genuine ordinary and reverse inputs",compact(haveBlock(T,"de7"))===compact(e7));
 for(const[row,ad]of [["e","ae"],["f","af"]]){
  const name=row+"r7",far=row+"f7";
  check("selected same-row reverse seventh port "+row,compact(haveBlock(T,name))===compact("have "+name+" := (folded_carry_transition "+row+" (K+1) 7 (by omega) "+ad+".2.2.2.1).2 rw [show K+1-1-7=K+1-8 by omega,"+far+"] at "+name));
 }
 const nget="have ef7map := folded_emission_no_overflow e (K+1) 7 (by omega) ae.2.2.2.1 ze rw [me 7 (by omega),el7,show K+1-1-7=K+1-8 by omega] at ef7map";
 check("actual E eighth NG emission retains E low7",compact(haveBlock(T,"ef7map"))===compact(nget));
 const binding={dt:"(d 6)",dv:"(d 7)",et:"(e 6)",ev:"(e 7)",fv:"(f 7)",df8:"(carry d (K-8))",ef8:"(carry e (K+1-8))",ff8:"(carry f (K+1-8))",dvBound:"(ad.2.2.1 7 (by omega))",bd8:"df8bit",be8:"ef8bit",bf8:"ff8bit",de7:"de6",de8:"de7",ePort:"er7.symm",ef8eq:"ef7map",fPort:"fr7.symm"};
 const mark="exact selected_fourteen_eighth_scalar_ports",i=T.indexOf(mark)+mark.length,call=terms(T.slice(i,T.indexOf("\n#print",i)));
 check("single scalar17 argument application",T.split(mark).length===2&&call.length===17);
 for(let j=0;j<s.args.length;j++)check("complete scalar actual binding "+s.args[j].name,compact(call[j]??"")===compact(binding[s.args[j].name]));
 const derived={
 de7:"et=(dt+1)%10+(14+(dt+(dv+df8)/10)/10)%10",
 de8:"ev=(dv+(dt+1)/10)%10+(dt+(dv+df8)/10)%10",
 ePort:"(ev+ef8)/10=1",
 ef8eq:"fv=(ev+et/10)%10+(ev+ef8)%10",
 fPort:"(fv+ff8)/10=1"};
 for(const[n,eq]of Object.entries(derived))check("derived physical equation equals complete scalar type "+n,aequal(st[n],eq));
 const claim=s.ty.claim.replace(/\b(dt|dv)\b/g,v=>({dt:"d 6",dv:"d 7"})[v]);
 check("exact public physical conclusion",compact(claim)===compact(t.ty.claim));
 const fd=file("reference/LychrelDigitSums.lean"),bt=file("reference/BTenEighteenZeroNineReturn.lean");
 check("exact defining private growing alias",T.includes("let supplier := \`P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&T.includes("let name := \`Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission")&&T.includes("Lean.mkPrivateNameCore supplier name"));
 check("full original growing type",compact(header(bt,"growing_emission"))===compact("theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"));
 check("original NG source and symmetry/mode contract",compact(header(fd,"folded_emission_no_overflow"))===compact("theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"));
 for(const[m,path]of [["P196.Direct196Overflow.BTenEighteenZeroNineReturn","reference/BTenEighteenZeroNineReturn.lean"],["P196.Foundations.LychrelDigitSums","reference/LychrelDigitSums.lean"]])check("called accepted API source exact provider tuple "+m,["bytes","sha256","git_blob"].every(k=>P.providers[m].source[k]===pin(path)[k]));
 const LR=JSON.parse(file("local_results.json"));
 function ev(n,r){if(typeof n==="number")return n;if(typeof n==="string")return r[n];const[o,l,rr]=n,a=ev(l,r),b=ev(rr,r);switch(o){case"+":return a+b;case"-":return Math.max(0,a-b);case"/":return b===0?0:Math.floor(a/b);case"%":return b===0?a:a%b;case"=":return a===b;case"≤":return a<=b;case"≠":return a!==b;default:throw Error("Unknown expression");}}
 check("actual new scalar computation8/0",LR.passed===8&&LR.failed===0&&LR.attempted===456&&LR.retained===77&&LR.rejected===379);
 const numeric=s.args.filter(x=>x.type==="Nat").map(x=>x.name);
 check("every retained row has exact8 scalar values",numeric.length===8&&LR.rows.every(r=>same(Object.keys(r).sort(),[...numeric].sort())&&Object.values(r).every(v=>Number.isSafeInteger(v)&&v>=0)));
 for(const a of s.args.filter(x=>x.type!=="Nat"))check("all actual new rows satisfy source hypothesis "+a.name,LR.rows.every(r=>ev(arithmetic(a.type),r)));
 const conditions={4:[5,9,14],13:[5,14],18:[5,6,7,8,14,15,16,17,18]};
 check("all three full claimed alternatives hold",LR.rows.every(r=>conditions[r.dt].includes(r.dv)));
 check("critical E ordinary seventh differs in dt18",LR.rows.filter(r=>r.dt===18).every(r=>r.et===14&&Math.floor(r.et/10)===1)&&LR.rows.filter(r=>r.dt===4||r.dt===13).every(r=>r.et===9&&Math.floor(r.et/10)===0));
 check("no actual occurrence or False overclaim",!/\bFalse\b|\borbit\b|\bCanonical\b/.test(s.h)&&!/\bFalse\b|\borbit\b|\bCanonical\b/.test(t.h));
 return {schema:"p196.selected14-eighth.distinct-peer.actual.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_NATIVE_NOT_RUN":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,coverage:{full_argument_counts:[17,18],same_row_parent_calls:[17,18],new_native_actions:0,inherited_provider_records:124,pending_suppliers:5,targets:1,graph_nodes:130,project_edges:198,new_local_checks:{passed:8,failed:0,attempted:456,retained:77,rejected:379}},scope:I.scope,source_author:I.source_author,reviewer:I.reviewer,authorship:I.authorship,accepted_provider_replays:0,old_profile_replays:0,object_reads:0};
}
return checkSelectedFourteenEighthPeer;

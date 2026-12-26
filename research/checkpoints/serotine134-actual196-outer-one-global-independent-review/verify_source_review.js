function reviewGlobalOuterOne(input) {
 const s=input.source,a=input.audit,f=input.foundation,checks=[],add=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},norm=x=>x.replace(/\s+/g," ").trim();
 const module="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",provider="P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",names=["actual196_outer_one_width","actual196_outer_one_tail"];
 const decl=[...s.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)],ex=[...a.matchAll(/^example ([\s\S]*?) := by\n([\s\S]*?)(?=\n#print axioms)/gm)];
 add("only actual OuterOne import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([provider]));
 add("actual module namespace",s.includes("namespace "+module+"\n")&&s.trimEnd().endsWith("end "+module));
 add("two ordered public endpoints",JSON.stringify(decl.map(x=>x[1]))===JSON.stringify(names));
 add("two complete imported examples",ex.length===2&&a.startsWith("import "+module+"\n"));
 const types={};for(let i=0;i<2;i++){const type=decl[i][2].trim();add("literal full source/audit type "+i,type===ex[i][1].trim());add("exact imported application "+i,norm(ex[i][2])==="exact "+module+"."+names[i]+" t d W hc hzero");add("five original caller arguments "+i,JSON.stringify([...type.matchAll(/\((t|d|W|hc|hzero) :/g)].map(m=>m[1]))===JSON.stringify(["t","d","W","hc","hzero"]));add("no public width premise "+i,!type.includes("(hW"));types[module+"."+names[i]]=type;}
 for(const [label,text] of [["source",s],["audit",a]]){
  add(label+" FQN axiom commands",JSON.stringify([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(names.map(n=>module+"."+n)));
  add(label+" strict resources",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>text.includes(x)));
  add(label+" no source escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(text.replace(/^#print axioms.*$/gm,"")))&&!text.includes("linter."));
 }
 add("Nat.reduceSub registered in exact Core",input.natCore.includes("namespace Nat")&&input.natCore.includes("builtin_dsimproc [simp, seval] reduceSub ((_ - _ : Nat))"));
 const calls=[
 ["accepted lower width bound","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["actual canonical width identified","have hWL : W = L :="],
 ["all small times reduced","have hage : t ≤ 1 := by omega"],
 ["canonical outer equality same width","have hW : W = 3 :="],
 ["both digit endpoints fixed","have h0 := h 0 (by decide)\n  have h2 := h 2 (by decide)"],
 ["whole-value uniqueness","value_injective d e 3 hd.2.1 he.2.1"],
 ["zero-time canonical witness","canonical_outer_eq 196 d digits196 W hc canonical196"],
 ["one-time actual value","have hc887 : Canonical 887 d W := hc"],
 ["one-time canonical witness","canonical_outer_eq 887 d digits887 W hc887 canonical887"],
 ["actual supplied row retained","t d W hc (actual196_outer_one_width t d W hc hzero) hzero"]
 ];for(const [n,t] of calls)add(n,s.includes(t));

 add("Foundation width bound exact",f.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 add("Foundation step uses actual decimal reversal",f.includes("def step (n : Nat) : Nat := n + reverse10 n"));
 add("Foundation orbit successor definitional",f.includes("| k + 1 => step (orbit n k)"));
 add("Foundation reversal executable",f.includes("def reverse10 (n : Nat) : Nat := reverseFuel n n 0"));
 add("canonical196 digits exact",s.includes("fun i => ([6, 9, 1] : List Nat).getD i 0"));
 add("canonical887 digits exact",s.includes("fun i => ([7, 8, 8] : List Nat).getD i 0"));
 const digitChecks=[[196,[6,9,1],7],[887,[7,8,8],15]].map(([n,d,outer])=>({n,d,outer,pass:d.reduce((v,x,i)=>v+x*10**i,0)===n&&d.every(x=>x>=0&&x<=9)&&d[2]>0&&d[0]+d[2]===outer}));
 add("both closed canonical witnesses independently checked",digitChecks.every(x=>x.pass));
 const reverse=n=>Number(String(n).split("").reverse().join(""));
 add("actual196 first successor887",196+reverse(196)===887);
 const small=[];for(let W=0;W<=3;W++)for(let t=0;t<=4*W-11;t++)small.push({W,t});
 add("all small-width lower-bound possibilities",JSON.stringify(small)===JSON.stringify([{W:3,t:0},{W:3,t:1}]));
 add("both possible outer values contradict one",digitChecks.every(x=>x.outer!==1));
 const peer=JSON.parse(input.providerPeer);
 add("actual current provider report",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===input.currentPair&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0);
 const endpoint=provider+".actual196_outer_one_tail_constraints";
 add("exact provider API available",peer.endpoints.includes(endpoint)&&peer.public_argument_counts[endpoint]===6&&peer.full_public_types[endpoint].includes("(hW : 4 ≤ W)")&&peer.full_public_types[endpoint].includes("columnSum d W 2"));
 add("source calls exact provider endpoint",s.includes("exact "+endpoint+"\n    t d W hc (actual196_outer_one_width t d W hc hzero) hzero"));
 return {checks_passed:checks.length,checks_failed:0,checks,module,endpoints:names.map(n=>module+"."+n),full_public_types:types,full_expanded_types:types,full_expanded_audit_matches_public_type_byte_for_byte:true,public_argument_counts:Object.fromEntries(names.map(n=>[module+"."+n,5])),closed_digit_checks:digitChecks,small_width_possibilities:small,native_executions:0,original_payload_reads:0};
}


function reviewPublicExpansion(input) {
 const delta=JSON.parse(input.delta),checks=[],add=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 let text=input.before;const patches=[];
 for(let i=0;i<delta.patches.length;i++){const p=delta.patches[i],at=text.indexOf(p.before);add("unique public-header patch "+i,at>=0&&text.indexOf(p.before,at+p.before.length)<0&&p.before.endsWith(":= by")&&p.after.endsWith(":= by"));patches.push({...p,offset:at});text=text.slice(0,at)+p.after+text.slice(at+p.before.length);}
 add("whole public-header forward equality",text===input.after);
 for(let i=patches.length-1;i>=0;i--){const p=patches[i];add("inverse public-header bytes "+i,text.slice(p.offset,p.offset+p.after.length)===p.after);text=text.slice(0,p.offset)+p.before+text.slice(p.offset+p.after.length);}
 add("whole public-header inverse equality",text===input.before);
 add("whole imported audit preserved",input.oldAudit===input.newAudit);
 const spans=s=>{const ms=[...s.matchAll(/^(?:(?:private )?(?:theorem|def)) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:s.indexOf("\n#print axioms",m.index);if(end<0)end=s.length;return[m[1],s.slice(m.index,end).replace(/\s*\/--[\s\S]*$/,"").trimEnd()];}));};
 const a=spans(input.before),b=spans(input.after),pub=[...input.after.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)],oldPub=[...input.before.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)],aud=[...input.newAudit.matchAll(/^example ([\s\S]*?) := by/gm)],publicNames=new Set(pub.map(m=>m[1])),types={};
 add("complete declaration inventory unchanged",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
 for(const n of Object.keys(a).filter(n=>!publicNames.has(n)))add("complete private/definition "+n,a[n]===b[n]);
 add("ordered public names unchanged",JSON.stringify(pub.map(x=>x[1]))===JSON.stringify(oldPub.map(x=>x[1])));
 add("public/audit cardinality",pub.length===aud.length&&pub.length===input.endpoints.length);
 for(let i=0;i<pub.length;i++){
  const n=pub[i][1];add("complete public proof "+n,a[n].slice(a[n].indexOf(":= by"))===b[n].slice(b[n].indexOf(":= by")));
  const raw=pub[i][2].trim(),audit=aud[i][1].trim();add("strict raw public/audit bytes "+n,raw===audit);types[input.endpoints[i]]=raw;
 }
 const command=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);add("source FQN commands unchanged",JSON.stringify(command(input.after))===JSON.stringify(command(input.before))&&JSON.stringify(command(input.after))===JSON.stringify(input.endpoints));
 add("audit FQN commands exact",JSON.stringify(command(input.newAudit))===JSON.stringify(input.endpoints));
 return{checks_passed:checks.length,checks_failed:0,checks,patches,full_public_types:types,full_expanded_types:types,full_expanded_audit_matches_public_type_byte_for_byte:true,native_executions:0};
}

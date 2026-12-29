"use strict";
function canonical(x){if(Array.isArray(x))return"["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x);}
function declarations(s){const starts=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];return Object.fromEntries(starts.map((m,i)=>{let end=starts[i+1]?.index??s.length;const close=s.indexOf("\nend ",m.index);if(close>=0&&close<end)end=close;return[m[3],{name:m[3],kind:m[2],private:!!m[1],start:m.index,name_end:m.index+m[0].length,text:s.slice(m.index,end).trimEnd()}];}));}
function explicitArguments(raw){let i=0,out=[];while(i<raw.length){while(/\s/.test(raw[i]||"")&&i<raw.length)i++;if(raw[i]!=="(")break;let depth=1,j=i+1;for(;j<raw.length&&depth;j++){if(raw[j]==="(")depth++;if(raw[j]===")")depth--;}if(depth)throw Error("Unbalanced binder");const group=raw.slice(i+1,j-1),head=group.slice(0,group.indexOf(":")).trim();out.push(...head.split(/\s+/));i=j;}return out;}

function checkCore(I,H){
 const rows=[],C=(id,pass)=>rows.push({id,pass:pass===true}),same=(a,b)=>canonical(a)===canonical(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const cfg=I.identity,T=I.core,R=I.refs,D=JSON.parse(T["REPAIR_DELTA.json"]),F=JSON.parse(T["MEASURED_FAILURE_BINDING.json"]),G=JSON.parse(R["historical-genuine"]),A=JSON.parse(T["API_BINDINGS.json"]);
 const before=R["before-source"],after=R["current-source"],B=declarations(before),N=declarations(after),names=Object.keys(N),changed=D.changed_private_declarations;
 const cm=JSON.parse(I.metadata.core),directory=JSON.parse(I.metadata.directory),sd=JSON.parse(I.metadata.source_directory);
 C("identity/core",cm.sha===cfg.core&&cm.tree.sha===cfg.tree&&cm.parents.length===1&&cm.parents[0].sha==="368be0cb04daea719ba63ff5e5e2b009d02275f2");
 C("identity/module",A.module==="P196.Actual196NongrowthAdjacency.NineFifteenOneTenIncoming");
 C("identity/current-source",pin(after,D.current_source)&&H(after).bytes===27755);
 C("identity/before-source",pin(before,D.failed_source)&&D.failed_source.commit==="f7cee212190ab759f1cacf4411a7ac938607b20b");
 C("identity/original-audit",pin(R["original-audit"],D.original_audit)&&R["original-audit"]===R["current-audit-copy"]);
 C("identity/current-core-source",T["sources/NineFifteenOneTenIncoming.lean.txt"]===after);
 C("identity/current-core-audit",T["sources/ImportedAudit.lean.txt"]===R["original-audit"]);
 for(const e of directory.filter(x=>x.type==="file")){const h=H(T[e.name]);C("actual-leaf/"+e.name,h.git_blob===e.sha&&h.bytes===e.size&&e.path===cfg.prefix+"/"+e.name);}
 for(const e of sd.tree){const h=H(T["sources/"+e.path]);C("actual-leaf/sources/"+e.path,h.git_blob===e.sha&&h.bytes===e.size&&e.mode==="100644");}
 C("actual-leaf/count",Object.keys(T).length===8&&directory.filter(x=>x.type==="file").length===6&&sd.tree.length===2);
 for(const e of I.reference_origins)C("reference/"+e.id,pin(R[e.id],e));
 C("delta/count",D.exact_frame_count===2&&D.frames.length===2&&D.delta_bytes===84&&H(after).bytes-H(before).bytes===84);
 C("delta/targets",same(changed,["incoming_nine_family_nongrowing","incoming_four_seventeen_ten_fourteen"]));
 let transformed=before;
 for(const [i,f] of D.frames.entries()){
  C("frame/"+i+"/before-unique",transformed.split(f.before).length-1===1);
  C("frame/"+i+"/within-declaration",B[f.declaration].text.includes(f.before)&&N[f.declaration].text.includes(f.after));
  const oldLine=before.slice(0,before.indexOf(f.before)+f.before.length).split("\n").length;
  C("frame/"+i+"/measured-line",oldLine===f.original_line);
  transformed=transformed.replace(f.before,f.after);
 }
 C("delta/full-forward",transformed===after);
 for(const [i,f] of [...D.frames].reverse().entries()){C("inverse/"+i+"/unique",transformed.split(f.after).length-1===1);transformed=transformed.replace(f.after,f.before);}
 C("delta/full-inverse",transformed===before);
 C("declarations/count",names.length===30&&Object.keys(B).length===30&&same(names,Object.keys(B)));
 for(const name of names){
  C("header/"+name,B[name].text.slice(0,B[name].text.indexOf(":="))===N[name].text.slice(0,N[name].text.indexOf(":=")));
  if(!changed.includes(name))C("literal/"+name,N[name].text===B[name].text);
 }
 C("declarations/changed-set",same(names.filter(n=>B[n].text!==N[n].text),changed));
 C("declarations/private-only",changed.every(n=>B[n].private&&N[n].private));
 const publicNames=names.filter(n=>!N[n].private),ep=A.endpoints[0],short=ep.split(".").at(-1);
 C("public/count",publicNames.length===1&&publicNames[0]===short&&A.endpoints.length===1);
 const b=N[short],raw=after.slice(b.name_end,after.indexOf(":=",b.name_end));
 const audit=R["original-audit"],examplePos=audit.indexOf("example")+7,auditRaw=audit.slice(examplePos,audit.indexOf(":=",examplePos));
 C("public/whole-proof",N[short].text===B[short].text);
 C("public/raw-3357",H(raw).bytes===3357&&raw===auditRaw);
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])C("api/historical-map/"+k,same(A[k],G[k]));
 C("api/raw-public",A.raw_public_types[ep]===raw);
 C("api/raw-expanded",A.raw_expanded_types[ep]===auditRaw);
 C("api/trimmed",A.full_public_types[ep]===raw.trim()&&A.full_expanded_types[ep]===auditRaw.trim());
 C("api/raw-pins",pin(raw,A.raw_public_type_pins[ep])&&pin(auditRaw,A.raw_expanded_type_pins[ep]));
 const args=explicitArguments(raw);
 C("api/argument-order",same(args,["k","W","d","a","b","hcanon","hW","haBit","hbBit","h0","h1","h2","h3"])&&same(args,A.argument_order[ep]));
 C("api/numeric-count",A.explicit_imported_types===1&&A.full_type_count===1&&A.full_endpoint_count===1&&A.explicit_argument_counts[ep]===13);
 C("api/call",same(A.calls[ep],{name:ep,args})&&same(A.audit_callers[ep],{name:ep,args})&&audit.includes("  exact "+ep+" "+args.join(" ")));
 C("api/source-prints",same(after.split("\n").filter(x=>x.startsWith("#print axioms ")),before.split("\n").filter(x=>x.startsWith("#print axioms ")))&&after.includes("#print axioms "+ep));
 C("api/audit-print",audit.includes("#print axioms "+ep)&&audit===I.core["sources/ImportedAudit.lean.txt"]);
 C("preservation/imports",same(after.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"])&&same(after.split("\n").filter(x=>x.startsWith("import ")),before.split("\n").filter(x=>x.startsWith("import "))));
 C("preservation/no-new-hole",!/\b(sorry|admit|axiom|unsafe)\b/.test(after.replace(/#print axioms[^\n]*/g,"")));
 C("preservation/options",same(after.split("\n").filter(x=>x.startsWith("set_option ")),before.split("\n").filter(x=>x.startsWith("set_option "))));
 const p=N[changed[0]].text,q=N[changed[1]].text;
 C("proof/first-supplier",p.includes("obtain ⟨hp3,hl4,hh4⟩ := ng_nine_fourth _ a b _ _ haBit hbBit\n    (ng_cell p L 3 1 a (8+9*b) ha (by omega) hng hl3 hh3 h3)"));
 C("proof/first-width",p.includes("(L = 8 → a+b = 1)")&&p.includes("intro h8\n    have hi : L-4 = 4 := by omega"));
 C("proof/first-normalization",p.includes("have hh4' : carry p 4 = 1-b := by simpa only [hi] using hh4\n    change carry p 4 = a at hl4\n    omega"));
 C("proof/first-bit-bound",p.includes("(hbBit : b ≤ 1)")&&B[changed[0]].text.includes("(hbBit : b ≤ 1)"));
 C("proof/first-low-result",N.ng_nine_fourth.text.includes("x = 3+10*a+5*b ∧ l = a ∧ h = 1-b ")&&N.ng_cell.text.includes("NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) "));
 C("proof/second-low-result",N.ng_four_fourth.text.includes("x = 1+5*a+2*b ∧ l = 0 ∧ h = b "));
 C("proof/second-supplier",q.includes("obtain ⟨hp3,hl4,hh4⟩ := ng_four_fourth _ a b _ _ haBit hbBit\n    (ng_cell p L 3 1 0 (3+10*a+5*b) ha (by omega) hng hl3 hh3 h3)"));
 C("proof/second-width",q.includes("(L = 8 → b = 0)")&&q.includes("intro h8\n    have hi : L-4 = 4 := by omega"));
 C("proof/second-transitivity",q.includes("have hh4' : carry p 4 = b := by simpa only [hi] using hh4\n    change carry p 4 = 0 at hl4\n    exact hh4'.symm.trans hl4"));
 C("proof/no-branch-change",p.slice(0,p.indexOf("  · intro h8"))===B[changed[0]].text.slice(0,B[changed[0]].text.indexOf("  · intro h8"))&&q.slice(0,q.indexOf("  · intro h8"))===B[changed[1]].text.slice(0,B[changed[1]].text.indexOf("  · intro h8")));
 C("failure/identity",F.run_id===52428315379&&F.job_id===162181232646&&F.attempt===1&&F.failed_module===A.module&&F.failed_stage==="03-compile");
 C("failure/source",same(F.failed_source,D.failed_source));
 C("failure/derived-whole-pin",pin(R["derived-diagnostics"],F.derived_diagnostics)&&F.derived_diagnostics.commit===cm.parents[0].sha);
 C("failure/observations",R["derived-diagnostics"].startsWith(F.observed_errors)&&same(F.measured_lines,[333,368]));
 C("failure/nonaccepted",F.current_source_native_verified===false&&F.failed_stage_sorryAx.includes("no accepted authority"));
 C("historical/source-binding",G.source_commit===D.failed_source.commit&&pin(before,G.source)&&pin(audit,G.audit));
 C("historical/count-attribution",G.checks_passed===172&&G.checks_failed===0&&G.native_acceptance===false);
 C("historical/authority-disclosed",F.historical_genuine.current_authority===false&&F.historical_genuine.qualification.includes("did not detect"));
 C("findings/count",I.findings.length===7);
 for(const f of I.findings)C("findings/"+f.id,!!f.scope&&!!f.conclusion&&!!f.evidence&&f.review_basis.includes("unchanged mathematics"));
 const status=JSON.parse(T["SOURCE_STATUS.json"]);
 C("status/source-only",status.native_acceptance===false&&status.lean_compiler_invoked===false&&status.kernel_verified===false);
 C("status/no-math-expansion",status.mathematical_claim_changed===false&&status.public_type_changed===false&&status.public_proof_changed===false&&status.audit_changed===false);
 return{schema:"p196-r134-nine-fifteen-carry-core-source-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,old_suite_replays:0,lean_invocations:0};
}
module.exports={checkCore,canonical,declarations,explicitArguments};

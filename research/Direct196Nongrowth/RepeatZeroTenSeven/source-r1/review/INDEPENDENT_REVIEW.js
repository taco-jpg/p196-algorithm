export function review(inputs,pin) {
  const packet=JSON.parse(inputs.packet_raw),supplierReview=JSON.parse(inputs.supplier_review_raw),checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const f=packet.files,get=p=>typeof f[p]==="string"?f[p]:f[p].content;
  const srcPath="source/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean";
  const oldPath="original/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean";
  const source=get(srcPath),old=get(oldPath),audit=get("ImportedAudit.lean.txt");
  const m=JSON.parse(get("ENDPOINTS.json")),record=JSON.parse(get("original/compile.json")),log=get("original/compile.log");
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  ck("exact.packet",pin(inputs.packet_raw).git_blob==="449dc54b352ee90fc09d7dd58fc22e9299257f0d"&&pin(inputs.packet_raw).sha256==="ff0b4907591762bae1e21c0e36c21479bfdebeb692822c56c39f7a4e5fc80267");
  for(const[path,v]of Object.entries(f))ck("file."+path,typeof v==="string"||pinEq(pin(v.content),v));
  ck("repaired.source.pin",pinEq(pin(source),packet.source)&&packet.source.sha256==="c967b5b6712776673a87108d88f392a1af81ec72ae099425881bd6ba8338befa");
  ck("original.source.pin",pin(old).git_blob==="dd1796b3a0306b269de4f99e7671909fed8ead78"&&pin(old).sha256===record.source_sha256);
  ck("original.audit.pin",pinEq(pin(audit),packet.audit)&&packet.audit.sha256===record.audit_source_sha256);
  ck("original.log.pin",pin(log).sha256===record.log_sha256&&pin(log).git_blob===packet.original_failure.log);
  ck("original.failed.identity",packet.original_failure.run===51948832002&&packet.original_failure.job===160615882341&&packet.original_failure.attempt===1&&packet.original_failure.candidate==="5f4d64d5b56c921a2e21beba0ed86e087d231f70");
  ck("original.failure.not.acceptance",record.exit_code===1&&record.status==="FAIL"&&log.includes("sorryAx"));
  ck("original.elapsed.exact",record.seconds===packet.original_failure.seconds);
  const diagnostics=[...log.matchAll(/\.lean:(\d+):(\d+): error: (.+)/g)].map(x=>({line:Number(x[1]),column:Number(x[2]),message:x[3]}));
  ck("exact.three.original.diagnostics",JSON.stringify(diagnostics)===JSON.stringify([270,271,272].map(line=>({line,column:24,message:"omega could not prove the goal:"}))));
  const before="    · have hBad := h.1; omega",patches=[14,17,18].map(n=>({n,before,after:"    · have hBad : u r = "+n+" := h.1\n      exact False.elim ((by decide : (9 : Nat) ≠ "+n+") (hURNine.symm.trans hBad))"}));
  ck("three.old.locations",old.split(before).length-1===3);
  let rebuilt=old;
  for(const p of patches)rebuilt=rebuilt.replace(p.before,p.after);
  ck("independent.forward.exact",rebuilt===source);
  let reversed=source;
  for(const p of patches){
    ck("one.repaired.branch."+p.n,source.split(p.after).length-1===1);
    reversed=reversed.replace(p.after,p.before);
    ck("typed.same.local.u.r."+p.n,p.after.includes("have hBad : u r = "+p.n+" := h.1"));
    ck("explicit.kernel.contradiction."+p.n,p.after.includes("(by decide : (9 : Nat) ≠ "+p.n+") (hURNine.symm.trans hBad)"));
  }
  ck("independent.reverse.exact",reversed===old);
  ck("no.residual.failed.branch",!source.includes(before));
  ck("delta258.bytes",pin(source).bytes-pin(old).bytes===258);
  const body="theorem "+packet.endpoint.split(".").pop()+"\n";
  const os=old.indexOf(body),ss=source.indexOf(body),oe=old.indexOf(" := by\n",os),se=source.indexOf(" := by\n",ss);
  const oldHeader=old.slice(os,oe),header=source.slice(ss,se);
  ck("entire.public.header.type.literal",header===oldHeader);
  ck("all.private.helpers.prefix.literal",source.slice(0,ss)===old.slice(0,os));
  const afterBranch="  obtain ⟨hER,hEBackR,hELowB,hAR⟩ := hEProfile";
  ck("entire.following.proof.literal",source.slice(source.indexOf(afterBranch))===old.slice(old.indexOf(afterBranch)));
  ck("entire.earlier.proof.literal",source.slice(ss,source.indexOf(patches[0].after))===old.slice(os,old.indexOf(before)));
  ck("parent.literal.application",source.includes("a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile"));
  ck("whole.parent.retained",source.includes("refine ⟨hParent,?_⟩"));
  ck("existing.current.alias.chain",["let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let r := p+1","let b := r+1"].every(s=>source.includes(s)));
  ck("u.r.nine.bound.before.branch",source.includes("change Q j=4 → Q m=5 → Q k=5 → u r=9 → _")&&source.includes("intro hQFour hQFive hQRepeat hURNine"));
  ck("four.case.order.literal",source.includes("rcases hProfiles with h | h | h | h\n    · exact h.2"));

  function binders(s){let d=0,a=0,z=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(d===0)a=i+1;d++;}else if(s[i]===")"){d--;if(d===0){const b=s.slice(a,i),j=b.indexOf(":");if(j>=0)z.push(...b.slice(0,j).trim().split(/\s+/));}}}return z;}
  function terms(s){let d=0,a=-1,z=[];for(let i=0;i<s.length;i++){if(!/\s/.test(s[i])&&a<0)a=i;if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(d===0&&/\s/.test(s[i])&&a>=0){z.push(s.slice(a,i));a=-1;}}if(a>=0)z.push(s.slice(a));return z;}
  const argEnd=header.indexOf(" :\n"),publicArgs=header.slice(body.length,argEnd),publicNames=binders(publicArgs);
  ck("unchanged25.public.arguments",publicNames.length===25&&JSON.stringify(publicNames)===JSON.stringify(binders(oldHeader.slice(body.length,oldHeader.indexOf(" :\n")))));
  const supplier=supplierReview.ten_seven;
  ck("cached.supplier.review.identity",pin(inputs.supplier_review_raw).git_blob==="cb225bb1afd162eaf1a1c5244fb9cc1eedc51145");
  ck("supplier.source.identity",supplier.source.git_blob==="07ed5d7fdb8b7334756437310066c51ef44e88cc"&&supplier.source.sha256==="fbc74aaf2ea8f4df821ac4f2725f1844302d6cc5e65a949d41eb70e077e111b8");
  ck("supplier18.public.arguments",supplier.arguments.length===18&&binders(supplier.header.slice(supplier.header.indexOf("\n")+1,supplier.header.indexOf(" :\n"))).length===18);
  const callName="ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming",cs=source.indexOf(callName),ce=source.indexOf("\n  exact ⟨hNarrow,hPhysical⟩",cs),call=terms(source.slice(cs,ce));
  const expected=["a","e","A","E","r","ha","he","hAE","hag","heg","hae","hRoom","hER","hEBackR","hELowB","hAR","hALowB","hNextNine"];
  ck("one.exact18.call",source.split(callName).length-1===1&&call.length===19);
  for(let i=0;i<18;i++)ck("supplier.argument."+i+"."+supplier.arguments[i],call[i+1]===expected[i]);
  ck("supplier.call.entire.old.literal",source.slice(cs,ce)===old.slice(old.indexOf(callName),old.indexOf("\n  exact ⟨hNarrow,hPhysical⟩",old.indexOf(callName))));
  ck("both.supplier.results.retained",source.includes("exact ⟨hNarrow,hPhysical⟩"));
  ck("imports.exact",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(old.split("\n").filter(x=>x.startsWith("import ")))&&m.imports.length===2);
  const aaStart=audit.indexOf("example\n")+8;let aaDepth=0,aaEnd=-1;
  for(let z=aaStart;z<audit.length;z++){if(audit[z]==="(")aaDepth++;if(audit[z]===")")aaDepth--;if(aaDepth===0&&audit.slice(z,z+3)===" :\n"){aaEnd=z;break;}}
  const auditArgs=audit.slice(aaStart,aaEnd);
  ck("audit.argument.names.order",JSON.stringify(binders(auditArgs))===JSON.stringify(publicNames));
  ck("audit.pre-profile.arguments.literal",auditArgs.slice(0,auditArgs.indexOf("(hProfile"))===publicArgs.slice(0,publicArgs.indexOf("(hProfile")));
  ck("audit.profile.explicit.expansion.retained",auditArgs.includes("(hProfile : (\nlet a := a;")&&!auditArgs.includes("hProfile : FiveFollowingProfile"));
  ck("audit.metadata.renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x+"\n").join("")===audit);
  ck("one.full.audit",m.endpoints.length===1&&m.endpoints[0]===packet.endpoint&&m.type_examples.length===1);
  ck("audit.original.identity",m.audit_bytes===pin(audit).bytes&&m.audit_sha256===pin(audit).sha256);
  ck("historical.metadata.original.source",m.source_bytes===12038&&m.source_sha256===pin(old).sha256);
  ck("current.packet.repaired.source",packet.source.bytes===12296&&packet.source.sha256===pin(source).sha256);
  ck("no.holes.custom.axioms.native-eval",!/(^|\n)\s*(axiom|opaque|unsafe)\b|\b(sorry|admit|native_decide)\b|#eval/.test(source));
  ck("one.public.axiom.query",source.split("#print axioms ").length-1===1&&source.includes("#print axioms "+packet.endpoint));
  ck("strict.original.limits.bound",record.limits.memory_bytes===8589934592&&record.limits.cpu_seconds===1200&&record.limits.wall_seconds===1200&&record.LEAN_NUM_THREADS==="1"&&record.command.includes("-DwarningAsError=true")&&record.command.includes("-j1"));
  const authorBuilder=Function(get("repair_source.mjs")+";return repairTenSeven;")();
  ck("author.generator.reproduces.exact.source",authorBuilder(old)===source);
  ck("new.native.not.claimed",packet.native_executions===0);
  const findings=[
    "The three recorded errors are exactly the original omega goals at 270:24, 271:24 and 272:24. No extra original failure or source-location inference is added.",
    "Each new hBad has the explicit type u r = 14, 17 or 18, matching the corresponding retained branch projection h.1.",
    "The existing hURNine has type u r = 9; hURNine.symm.trans hBad therefore has type 9 = 14, 17 or 18.",
    "The explicit Nat decidable inequalities yield False. False.elim closes the existing E/A profile goal without introducing a premise.",
    "The successful u r=9 branch still returns h.2 unchanged, and all nonchanged branch profiles remain available in the whole parent.",
    "Exactly the three original proof snippets change. The entire public header/type, all private declarations, the preceding proof and the following proof are byte-identical.",
    "All 25 public arguments and both original imports remain unchanged.",
    "The accepted TenSeven supplier's complete 18-argument call is literal to the original source and matches the held exact public header.",
    "Both narrow-point and incoming A/E conclusions are returned, preserving the E8 and E17 alternatives with their opposite A carry information.",
    "The full1 audit is unchanged and its metadata renderer exactly reproduces all 15797 bytes.",
    "ENDPOINTS.json deliberately retains the original 12038/5eef source guard as history. A fresh R1 controller must bind the top-level repaired 12296/c967 source guard while retaining the audit.",
    "The original error log contains sorryAx because its proof failed; the repaired source contains no hole, custom axiom or unsafe/native evaluator. No repaired compilation or acceptance is claimed."
  ];
  return {schema:"p196-independent-narrow-source-repair-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_REPAIR_NATIVE_PENDING":"FAIL",
    reviewer:"direct196_frontier",author:"root",module:packet.module,endpoint:packet.endpoint,
    checks,check_count:checks.length,findings,finding_count:findings.length,patches,
    source:pin(source),original_source:pin(old),audit:pin(audit),public_arguments:publicNames,
    public_header_type:header,supplier_header:supplier.header,supplier_call_arguments:expected,
    original_diagnostics:diagnostics,original_compile_record:record,
    metadata_scope:"original metadata preserved; fresh controller must use repaired source pin",
    source_correction_requested:false,native_execution:false,provider_original_acquisition:false,
    checker_history:"The first checker assumed the audit hProfile premise remained abbreviated. Its existing explicit expansion was then parsed and checked without changing any source or audit byte.",
    scope:"Independent exact three-delta source/API review; no broad proof re-review or native rerun"};
}

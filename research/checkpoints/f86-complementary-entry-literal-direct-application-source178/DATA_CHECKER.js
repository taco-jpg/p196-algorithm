function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}
function verifyComplementaryAuditDirect(files,H) {
 const checks=[];const add=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=s=>H.fingerprint(s);
 const source=files["source/NormalSixteenHighBoundaryComplementaryEntry.lean"];
 const old=files["prior/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"];
 const current=files["audit/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"];
 const delta=JSON.parse(files["AUDIT_PROOF_DELTA.json"]);
 const interfaces=JSON.parse(files["PUBLIC_INTERFACE_BINDINGS.json"]);
 const report=JSON.parse(files["evidence/LEAN_VERIFICATION.json"]);
 const scope=JSON.parse(files["evidence/FAILURE_SCOPE.json"]);
 const enc=JSON.parse(files["evidence/OBJECT_ENCODING.json"]);
 const sd=decls(source),od=decls(old),nd=decls(current);
 add("exact compiled source fingerprint",eq(fp(source),delta.source));
 add("exact failed audit fingerprint",eq(fp(old),delta.original_audit));
 add("exact proposed audit fingerprint",eq(fp(current),delta.corrected_audit));
 add("three exact audit replacements",delta.exact_replacements.length===3);
 add("three old and current literal declarations",od.length===3&&nd.length===3);
 add("13/14/51 literal argument counts",eq(nd.map(d=>args(d.telescope).length),[13,14,51]));
 let forward=old,inverse=current;
 for(const [i,r] of delta.exact_replacements.entries()){
  add("unique old proof "+i,forward.split(r.before).length===2);
  forward=forward.replace(r.before,r.after);
  const oldd=od[i],newd=nd[i],src=sd.find(d=>d.name===interfaces[i].source);
  add("complete literal header unchanged "+i,oldd.header===newd.header);
  add("complete literal telescope unchanged "+i,oldd.telescope===newd.telescope);
  add("complete expanded proposition unchanged "+i,oldd.type===newd.type);
  add("interface bodies are current source and literal "+i,interfaces[i].literal_header===oldd.header&&interfaces[i].source_header===src.header&&interfaces[i].literal_type===oldd.type&&interfaces[i].source_type===src.type);
  add("same ordered source and literal arguments "+i,eq(args(src.telescope),args(newd.telescope))&&eq(r.arguments,args(newd.telescope)));
  const call=r.called_declaration+" "+r.arguments.join(" ");
  add("fully qualified exact public source application "+i,r.called_declaration==="P196.Research.NormalSixteenHighBoundaryComplementaryEntry."+src.name&&newd.proof.trim()===call);
  add("original same call supplied to simpa "+i,oldd.proof.trim().endsWith("("+call+")"));
  add("original proof unfolds only named definitions "+i,/^\s*by\s+simpa only \[[\s\S]+\] using\s*\(P196\./.test(oldd.proof)&&!oldd.proof.includes("Nat."));
  add("current proof has no tactics or new proof inputs "+i,!/\b(sorry|admit|axiom|by|simpa|omega)\b/.test(newd.proof));
 }
 for(const r of [...delta.exact_replacements].reverse()){
  add("unique new inverse proof "+r.literal,inverse.split(r.after).length===2);
  inverse=inverse.replace(r.after,r.before);
 }
 add("whole forward text equals current",forward===current);
 add("whole inverse text equals failed audit",inverse===old);
 add("all imports namespace options and axiom prints outside replacements exact",forward===current&&inverse===old);
 add("saved report remains FAILED",report.status==="FAILED");
 add("source commit is actual corrected source",report.source_commit==="c1cca49e9a479dcf31e85f6f8ced37f3ca5159aa");
 add("source readback is exact corrected source readback",report.source_readback==="fab966781fe5a032d257ca3edcdc02d5f4f0dca3");
 add("saved report source bytes equal complete source",eq(report.sources.source.binding,fp(source)));
 add("saved report failed audit bytes equal complete old audit",eq(report.sources.audit.binding,fp(old)));
 add("exact three actual stages preserved",report.stages.length===3&&report.native_processes_started===3);
 add("compile and default replay passed",report.stages[0].stage==="compile"&&report.stages[0].returncode===0&&!report.stages[0].timed_out&&report.stages[1].stage==="official_replay"&&report.stages[1].returncode===0&&!report.stages[1].timed_out);
 add("literal audit timeout preserved",report.stages[2].stage==="literal_audit"&&report.stages[2].returncode===-9&&report.stages[2].timed_out);
 for(const [i,s] of report.stages.entries()){
  add("complete saved log binding "+i,eq(fp(files["evidence/"+s.log]),s.log_binding));
  add("same saved object across actual stages "+i,eq(s.object,enc.raw_object));
  add("actual source input postcheck preserved "+i,s.input_postcheck.exact===true&&s.input_postcheck.input_objects===70&&s.input_postcheck.standard_objects===1471&&s.input_postcheck.runtime_components===5&&s.input_postcheck.source_files===2);
 }
 add("literal and official replay logs remain empty",files["evidence/02_official_replay.log"]===""&&files["evidence/03_literal_audit.log"]==="");
 add("saved raw object identity exact",enc.raw_object.bytes===1081720&&enc.raw_object.sha256==="f519af1b5877c61d3c931d38b13d1b1fc28f184f3054de607601695d21c801ed");
 add("nine ordered object segments are referenced without new decoding",enc.segments.length===9&&enc.exact_roundtrip===true);
 add("all prior and current cost strings retained",report.prior_consumed_seconds==="16.360649335"&&report.current_charge_seconds==="83.589852623"&&report.all_component_seconds==="99.950501958"&&scope.all_component_seconds===delta.prior_full_cost_seconds);
 add("old failure stays unadmitted",scope.accepted_object===false&&report.canonical_pool_admission===false);
 add("unknown timeout cause and hotspot retained",scope.timeout_cause==="UNESTABLISHED"&&scope.measured_audit_hotspot==="UNESTABLISHED"&&delta.timeout_cause==="UNESTABLISHED");
 add("no accepted parent stage rerun",report.accepted_parent_stages_rerun===0);
 add("current proposal has no native execution or acceptance",delta.new_native_calls===0&&delta.component_accepted===false&&delta.status==="SOURCE_ONLY_AUDIT_ELABORATION_PROPOSAL_UNCOMPILED");
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_BOUNDED_AUDIT_PROOF_DATA_CHECKS":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,native_calls:0,historical_suites_rerun:0,timeout_cause:"UNESTABLISHED",audit_compiled:false};
}

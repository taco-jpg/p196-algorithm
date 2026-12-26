function checkTenFourFiveRepair(input,hash,parser) {
 const checks=[];const C=(id,passed,details)=>checks.push({id,passed:!!passed,...(details===undefined?{}:{details})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=input.baseline_source.content,cur=input.current_source.content;
 for(const [key,r] of Object.entries({baseline_source:input.baseline_source,baseline_audit:input.baseline_audit,current_source:input.current_source,current_audit:input.current_audit,baseline_peer:input.baseline_peer})) C("pin_"+key,same(hash(r.content),r.pin));
 C("baseline_identity",input.baseline_source.commit==="ba06d35439e541c9f93c1344960830221da1a52b"&&input.baseline_source.pin.git_blob==="303870d61b217be7842e6648c56b89793d726688");
 C("paired_current_origins",input.current_source.commit===input.current_audit.commit);
 C("unchanged_audit",input.current_audit.content===input.baseline_audit.content);
 C("exact_fifty_byte_deletion",hash(old).bytes-hash(cur).bytes===50);
 C("four_frames",input.frames.length===4);
 C("four_measured_lines",same(input.deleted_lines.map(x=>x.original_line),[234,249,254,259]));
 let forward=old;
 for(const f of input.frames) {
  C("frame_before_unique_"+f.id,forward.split(f.before).length===2);
  C("one_decide_only_"+f.id,f.before.replace(/^ +decide\n/gm,"")===f.after&&(f.before.match(/^ +decide$/gm)||[]).length===1);
  forward=forward.replace(f.before,f.after);
 }
 C("full_forward",forward===cur);
 let inverse=cur;
 for(const f of input.frames.slice().reverse()) {
  C("frame_after_unique_"+f.id,inverse.split(f.after).length===2);
  inverse=inverse.replace(f.after,f.before);
 }
 C("full_inverse",inverse===old);
 const oldLines=old.split("\n"),newLines=cur.split("\n");
 C("four_line_delta",oldLines.length-newLines.length===4);
 C("exact_measured_deleted_lines",input.deleted_lines.every(x=>oldLines[x.original_line-1]===x.content&&/^ +decide$/.test(x.content)));
 const od=parser.declarations(old),nd=parser.declarations(cur);
 C("seventeen_declarations",od.length===17&&nd.length===17);
 C("same_order",same(od.map(x=>x.name),nd.map(x=>x.name)));
 for(let i=0;i<od.length;i++) {
  C("header_"+od[i].name,od[i].raw_type===nd[i].raw_type);
  if(od[i].name!==input.target_private) C("unchanged_declaration_"+od[i].name,od[i].whole===nd[i].whole);
 }
 const changes=od.filter((x,i)=>x.whole!==nd[i].whole);
 C("only_growing_private_changed",changes.length===1&&changes[0].private&&changes[0].name==="growing_ten_four_five"&&input.target_private===changes[0].name);
 const op=od.filter(x=>!x.private),np=nd.filter(x=>!x.private),ae=parser.auditExamples(input.current_audit.content);
 C("one_full_public_endpoint",np.length===1&&np[0].name===input.endpoint);
 C("entire_public_declaration_unchanged",np[0].whole===op[0].whole);
 C("one_literal_audit",ae.length===1);
 const full=input.module+"."+input.endpoint,rt=np[0].raw_type,args=parser.explicitArguments(rt);
 C("raw_audit_equality",rt===ae[0].raw_type);
 C("raw_type_2368",hash(rt).bytes===2368);
 C("trim_type_2362",hash(rt.trim()).bytes===2362);
 C("full_thirteen_callers",same(args,["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"]));
 C("literal_application",ae[0].body.trim().replace(/\s+/g," ")==="by exact "+full+" "+args.join(" "));
 const peer=JSON.parse(input.baseline_peer.content);
 C("genuine_baseline_schema",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("genuine_baseline_source",peer.source.sha256===input.baseline_source.pin.sha256||peer.source.source_sha256===input.baseline_source.pin.sha256||peer.source_sha256===input.baseline_source.pin.sha256);
 C("genuine_baseline_public_type",peer.full_public_types[full]===rt.trim());
 C("genuine_baseline_audit_type",peer.full_expanded_types[full]===ae[0].raw_type.trim());
 C("strict_options_unchanged",same(old.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm)));
 C("imports_unchanged",same(old.match(/^import .+$/gm),cur.match(/^import .+$/gm)));
 C("no_holes",!/(^|\s)(sorry|admit|native_decide)(\s|$)/m.test(cur));
 C("no_operational_calls",Object.values(input.prohibited_operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-source-repair-author-static-v1",status:failures.length?"FAIL":"PASS",module:input.module,source_commit:input.current_source.commit,audit_commit:input.current_audit.commit,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,full_public_types:{[full]:rt.trim()},full_expanded_types:{[full]:ae[0].raw_type.trim()},raw_public_types:{[full]:rt},raw_expanded_types:{[full]:ae[0].raw_type},argument_order:{[full]:args},changed_private_declarations:changes.map(x=>x.name),native_acceptance:false,lean_parser_execution:false,scalar_executions:0};
}

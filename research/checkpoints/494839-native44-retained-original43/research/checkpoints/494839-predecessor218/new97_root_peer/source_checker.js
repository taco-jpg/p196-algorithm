function review97Sources(api,control,sources,program,driver,oldProgram,oldDriver,programInverse,driverInverse,boundary,H) {
const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(label,pass)=>checks.push({label,pass:!!pass});
const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const bySha=new Map(Object.values(sources).map(x=>[x.pin.git_blob,x]));
for(const r of [...api.sources,...api.references])ck("whole_"+r.path,pinEq(bySha.get(r.git_blob)?.pin,r));
for(const r of [...api.own,...api.called]){
 const s=bySha.get(r.source.git_blob);const b=s?H.utf8(s.text):new Uint8Array(),f=H.utf8(r.full);
 ck(r.qualified_name+"_source",pinEq(s?.pin,r.source));
 ck(r.qualified_name+"_span",r.span.end_byte-r.span.start_byte===f.length&&f.every((v,i)=>b[r.span.start_byte+i]===v));
 ck(r.qualified_name+"_type_body_assembly",r.type+r.separator+r.body===r.full);
 for(const k of ["full","type","body"])ck(r.qualified_name+"_"+k+"_pin",pinEq(H.pin(r[k]),r[k+"_pin"]));
 ck(r.qualified_name+"_declaration",new RegExp("^(?:private )?"+r.kind+" "+r.name+"(?:\\s|\\s*:|$)").test(r.full));
}
ck("own_exact_declarations",api.own.length===10&&api.called.length===23&&eq(api.own.map(r=>r.name),["depth","rawNext","windowTarget","windowAllowed","windowClaim","window_members","caps_window57_mem","Certificate","caps_endpoint69","caps_empty69_excluded"]));
for(const r of api.sources){const s=bySha.get(r.git_blob).text;ck("no_holes_"+r.path,!/\\b(?:sorry|admit)\\b|^\\s*axiom\\s/gm.test(s));}
for(const f of control.top_level_functions){
 const s=bySha.get(f.source.git_blob);const b=s?H.utf8(s.text):new Uint8Array(),x=H.utf8(f.full);
 ck("control_"+f.name+"_identity",pinEq(s?.pin,f.source)&&pinEq(H.pin(f.full),f.full_pin));
 ck("control_"+f.name+"_span",f.span.end_byte-f.span.start_byte===x.length&&x.every((v,i)=>v===b[f.span.start_byte+i]));
 ck("control_"+f.name+"_signature_body",f.signature+f.body===f.full);
}
const block=control.unchanged_physics.full;
ck("unchanged_physics_full_pin",pinEq(H.pin(block),control.unchanged_physics));
ck("unchanged_physics_old_and_current_once",oldProgram.split(block).length===2&&program.split(block).length===2);
let forward="",reverse="",po=0,pn=0;
for(const [i,o]of programInverse.operations.entries()){
 ck("program_inverse_region_"+i,oldProgram.slice(o.old_start,o.old_end)===o.before&&program.slice(o.new_start,o.new_end)===o.after);
 forward+=oldProgram.slice(po,o.old_start)+o.after;po=o.old_end;
 reverse+=program.slice(pn,o.new_start)+o.before;pn=o.new_end;
}
forward+=oldProgram.slice(po);reverse+=program.slice(pn);
ck("program_whole_forward_reverse",forward===program&&reverse===oldProgram&&programInverse.original_full===oldProgram&&programInverse.current_full===program);
let fd=oldDriver;const revisions=[];
for(const [i,o]of driverInverse.operations.entries()){
 const at=fd.indexOf(o.before);ck("driver_inverse_"+i+"_unique",at>=0&&fd.indexOf(o.before,at+1)<0&&at===o.source_offset);
 revisions.push({at,before:o.before,after:o.after});
 if(at>=0)fd=fd.slice(0,at)+o.after+fd.slice(at+o.before.length);
}
let rd=fd;for(const o of revisions.slice().reverse()){ck("driver_reverse_region_"+o.at,rd.slice(o.at,o.at+o.after.length)===o.after);rd=rd.slice(0,o.at)+o.before+rd.slice(o.at+o.after.length);}
ck("driver_whole_forward_reverse",fd===driver&&rd===oldDriver&&driverInverse.original_full===oldDriver&&driverInverse.current_full===driver);
ck("boundary_program_driver",pinEq(H.pin(program),boundary.program)&&pinEq(H.pin(driver),boundary.driver));
return {schema:"p196-root-independent97-source-control-review-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},original_queries:0,native_invocations:0};
}

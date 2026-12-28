function checkProfilePilotPrograms(input){
 const hash=eval("("+load("p196_hash_utf8_function")+")"),gh=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")"),rows=[];
 function check(name,value,detail){rows.push({name,pass:!!value,...(detail===undefined?{}:{detail})});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function fn(text,name){const re=new RegExp("^def "+name+"\\(","m"),m=re.exec(text);if(!m)throw Error("Missing function "+name);const tail=text.slice(m.index),n=tail.slice(1).search(/^def [A-Za-z_]/m);return n<0?tail:tail.slice(0,n+1);}
 const ps=input.programs;
 for(const [role,p] of Object.entries(ps)){
  let current=p.baseline.text;
  for(const [i,e] of p.delta.body.edits.entries()){check(role+" edit "+i+" baseline slice",current.slice(e.index,e.index+e.old.length)===e.old);current=current.slice(0,e.index)+e.new+current.slice(e.index+e.old.length);}
  check(role+" complete forward",current===p.current.text);let inverse=current;
  for(const e of [...p.delta.body.edits].reverse()){if(inverse.slice(e.index,e.index+e.new.length)!==e.new)throw Error(role+" inverse slice");inverse=inverse.slice(0,e.index)+e.old+inverse.slice(e.index+e.new.length);}
  check(role+" complete inverse",inverse===p.baseline.text);
  check(role+" actual SHA256/bytes",same(hash(current),{sha256:p.current.pin.sha256,bytes:p.current.pin.bytes}));
  check(role+" actual Git blob",gh(current)===p.current.pin.blob);
 }
 for(const name of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])check("gate routine literal "+name,fn(ps.gate.baseline.text,name)===fn(ps.gate.current.text,name));
 for(const name of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])check("publication routine literal "+name,fn(ps.publication_helper.baseline.text,name)===fn(ps.publication_helper.current.text,name));
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"]){const old=ps[role].baseline.text,cur=ps[role].current.text;const head="def validate_and_copy_original(",b=old.indexOf(head),e=old.indexOf("\ndef ",b+1);const region=old.slice(b,e<0?undefined:e);check(role+" complete original validator literal",cur.includes(region),hash(region));}
 const wrapper=ps.wrapper.current.text,old=ps.wrapper.baseline.text;
 const p0=old.indexOf("    def public(pin):"),p1=old.indexOf("    def put(",p0);
 check("strict public consumer literal",wrapper.includes(old.slice(p0,p1)));
 check("one target source",input.source_records.body.targets.length===1&&input.targets[input.order[0]].source_blob==="c17ed5fcfa6c1f118add7dbf3167275cae627362");
 check("two unchanged endpoints",same(input.targets[input.order[0]].endpoints,input.baseline_target.endpoints));
 check("unchanged audit identity",["blob","sha256","bytes"].every(k=>input.targets[input.order[0]].audit[k]===input.baseline_target.audit[k]));
 check("source full identity",same(hash(input.source.text),{sha256:input.source.pin.sha256,bytes:input.source.pin.bytes})&&gh(input.source.text)===input.source.pin.blob);
 check("source imports literal",same([...input.source.text.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]),input.baseline_target.imports));
 check("source print endpoints literal",same([...input.source.text.matchAll(/^#print axioms (.*)$/gm)].map(m=>m[1]),input.baseline_target.endpoints));
 check("Root SOURCE02 peer bound",input.source_root_peer.blob==="9488496025546d0025f60430cda290ee543c8b3c");
 check("actual Root424 context",input.context.pin.blob==="1604081f92dd968823ef37abf37517a787c2cf03"&&input.context.counts.modules===424&&input.context.counts.files===1028);
 check("canonical421 qualification",input.canonical.pin.blob==="77cb877504fdb3dfa9eae4e36377a01472811ebf"&&input.canonical.requires_selected424===true);
 check("full staged file map",Object.keys(input.accepted_files).length===1028&&Object.keys(input.staged_files).length===1029&&Object.entries(input.accepted_files).every(([k,v])=>same(v,input.staged_files[k])));
 check("sole new staged source",Object.keys(input.staged_files).filter(k=>!(k in input.accepted_files)).join()==input.targets[input.order[0]].source);
 check("one module absent from accepted",input.context.target_already_accepted===false);
 check("exact222 accepted imports",input.import_closure.accepted_project_dependency_count===222&&input.import_closure.accepted_project_dependencies.length===222);
 check("original33 exact count retained",input.closed_group.original_dependency_count===421&&input.closed_group.original_target_order.length===33&&input.closed_group.modules.length===3);
 check("original33 failed status retained",input.closed_group.original_master_status==="failed"&&input.closed_group.original_publication_exit_code===0);
 check("original33 helper exact",wrapper.includes("REMAINING33_INPUTS_SHA = '"+input.closed_group.original_publication_helper.sha256+"'"));
 check("original33 caller exact",wrapper.includes("REMAINING33_CALLER_SHA = '"+input.closed_group.inputs_requirement.original_source_pins.sha256+"'"));
 check("original33 envelope exact",wrapper.includes("REMAINING33_ENVELOPE_SHA = '"+input.closed_group.original_caller_envelope.sha256+"'"));
 check("original33 isolated dispatch",wrapper.includes("if root == Path(REMAINING33_OUTPUT):")&&wrapper.includes("remaining33_inputs_api['validate_enveloped_caller']("));
 check("original33 exact helper declaration",wrapper.includes("run_name='exact_original_remaining33_inputs_only'"));
 check("preserve old36 hosted groups",input.old_group_count===36&&input.new_group_count===37);
 check("current1055 replaced by1029",wrapper.includes("len(expected_files) == 1029")&&!wrapper.includes("len(expected_files) == 1055"));
 check("new helper report pin",ps.report.current.text.includes(ps.publication_helper.current.pin.sha256));
 check("new helper gate pin",ps.gate.current.text.includes(ps.publication_helper.current.pin.sha256));
 check("new helper wrapper pin",wrapper.includes('PUBLISHER_SHA = "'+ps.publication_helper.current.pin.sha256+'"'));
 for(const role of ["publication_helper","publication_preflight"]){const s=ps[role].current.text;check(role+" new order hash",s.includes(input.order_sha256));check(role+" new inventory",s.includes(input.inventory.pin.blob));check(role+" fresh guard",s.includes(input.config.guard));}
 check("report exact two audits",ps.report.current.text.includes("envelope['endpoint_audit_count'] == 2")&&ps.report.current.text.includes("for name in pins['target_order']) == 2"));
 check("publication exact two audit validator",ps.publication_helper.current.text.includes('for n in selections) == 2'));
 check("native limits unchanged",["resource.RLIMIT_CPU","1200","1210","8 * 1024**3","-T1"].every(t=>ps.gate.baseline.text.includes(t)===ps.gate.current.text.includes(t)));
 check("object and default metadata caps unchanged",ps.publication_helper.current.text.includes("OBJECT_LIMIT = 32 * 1024 * 1024")&&ps.publication_helper.current.text.includes("TEXT_LIMIT = 8 * 1024 * 1024"));
 check("no native or ref action authorized",input.operations.native_calls===0&&input.operations.ref_actions===0&&input.operations.original_requests===0);
 return {schema:"p196.generic-seventeen-profile-pilot-program-checks.v1",status:rows.every(r=>r.pass)?"PASS_SOURCE_ONLY_UNINVOKED":"FAIL",checks:rows,total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,scope:"Exact derivative and bound metadata checks only. No helper, compiler, replay, audit, original, decoder or ref operation."};
}

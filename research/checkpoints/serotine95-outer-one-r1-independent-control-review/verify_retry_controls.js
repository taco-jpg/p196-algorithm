function pinText(text,U,G){const bytes=U.utf8encode(text),g=G.gitCreate(bytes.length);G.update(g,bytes);return {bytes:bytes.length,sha256:U.sha256(bytes),git_blob:G.finish(g)};}
function pythonRegions(text){
 const lines=text.split("\n"),offsets=[];let p=0;for(const l of lines){offsets.push(p);p+=l.length+1;}
 const entries=[],stack=[];
 for(let i=0;i<lines.length;i++){
  const m=lines[i].match(/^([ ]*)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/);if(!m)continue;
  const indent=m[1].length;while(stack.length&&stack[stack.length-1].indent>=indent)stack.pop();
  const name=[...stack.map(x=>x.name),m[3]].join(".");
  entries.push({name,short_name:m[3],kind:m[2],indent,start:offsets[i],line:i+1});stack.push({indent,name:m[3]});
 }
 return entries.map((e,j)=>{const next=entries.slice(j+1).find(x=>x.indent<=e.indent);let end=next?next.start:text.length;
  if(!next&&e.indent===0){const guard=text.indexOf("\nif __name__",e.start);if(guard>=0)end=guard+1;}
  return {...e,end,body:text.slice(e.start,end)};
 });
}

function verifyRetry(I,H,regions){
 const checks=[],check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const canon=x=>JSON.stringify((function f(v){if(Array.isArray(v))return v.map(f);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,f(v[k])]));return v})(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const eq=(a,b)=>canon(a)===canon(b),pin=H.pin,match=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1),get=(set,n)=>I[set][n].content,J=(set,n)=>JSON.parse(get(set,n));
 const c=I.cfg,cd=J("current","R1_CONTROL_DELTA.json"),md=J("current","R1_METADATA_DELTA.json"),scope=J("current","scope.json"),coreScope=J("core","scope.json"),contract=J("current","CONTROL_REVIEW_CONTRACT.json"),inventory=J("current","FULL_TYPE_INVENTORY.json"),prior=JSON.parse(I.previous_review.content),ctrl=get("current",c.controller),old=I.baseline_controller.content,workflow=I.baseline_workflow.content;
 check("prior.genuine-full-report",get("current","R1_PREVIOUS_CONTROL_REVIEW.json")===I.previous_review.content&&prior.reviewed_commit==="dc4281cbfc6db08c41c2931a65d7ac6247fd5f3b"&&prior.checks_passed===316&&prior.checks_failed===0&&prior.blockers.length===0,"Genuine previous review reused without re-executing its established engine analysis.");
 for(const [n,r] of Object.entries(I.current))check("current.whole-read."+n,pin(r.content).git_blob===r.sha,{bytes:pin(r.content).bytes,actual_read_commit:r.actual_read_commit||c.core});
 check("controller.baseline-pin",match(pin(old),prior.controller)&&match(pin(old),cd.controller.before),"Actual previously reviewed controller plus retired metadata binding.");
 check("controller.new-pin",match(pin(ctrl),cd.controller.after)&&pin(ctrl).git_blob===I.current[c.controller].sha,"Actual immutable retry controller.");
 check("controller.two-static-patches",cd.controller.patches.length===2&&cd.controller.patches[0].before.startsWith("TARGET_DESCRIPTOR_SHA=")&&cd.controller.patches[1].before.includes('"FULL_TYPE_INVENTORY.json"'),"Only descriptor and full-type inventory binding regions change.");
 let f=old,r=ctrl;
 for(const [i,p] of cd.controller.patches.entries()){check("controller.forward-occurrence."+i,f.split(p.before).length===2,p.label);f=f.replace(p.before,p.after);}
 for(const [i,p] of [...cd.controller.patches].reverse().entries()){check("controller.inverse-occurrence."+i,r.split(p.after).length===2,p.label);r=r.replace(p.after,p.before);}
 check("controller.whole-forward-inverse",f===ctrl&&r===old,"Both complete files are recovered byte-for-byte.");
 const br=regions(old),nr=regions(ctrl);
 check("callables.inventory",eq(br.map(x=>x.name),nr.map(x=>x.name))&&br.length===35,"All 32 callables plus class container and two stage closures retained.");
 for(const b of br)check("unchanged-region."+b.name,b.body===nr.find(x=>x.name===b.name).body,"Complete exact region; no parser, native method, resource, import or restoration edit.");
 for(const x of cd.whole_callable_regions){const a=br.find(y=>y.name===x.name),b=nr.find(y=>y.name===x.name);check("recorded-region-pin."+x.name,x.unchanged===true&&match(pin(a.body),x.before)&&match(pin(b.body),x.after),"Actual independent whole-region hash check.");}
 check("callables.all32",cd.whole_callable_regions.length===32&&cd.unchanged_region_count===32,"All original callables unchanged.");
 check("workflow.unchanged",cd.workflow.patches.length===0&&cd.workflow.unchanged===true&&match(pin(workflow),cd.workflow.before)&&match(pin(workflow),cd.workflow.after),"Complete known workflow remains identical.");
 const roles=["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings"];
 for(const role of roles){const expected=contract.roles[role],name=expected.path.slice(c.prefix.length+1),b=I.baseline_directory.find(x=>x.name===name),n=I.core_directory.find(x=>x.name===name);check("role."+role,expected.path===c.prefix+"/"+name&&n.sha===expected.git_blob&&n.size===expected.bytes&&(role==="controller"?match(pin(ctrl),expected):eq(expected,prior[role])&&b.sha===n.sha&&b.size===n.size),"Current role is the exact new controller or the exact previously reviewed unchanged object.");}
 check("scope.counts",scope.new_module_count===2&&scope.new_endpoint_count===6&&scope.new_native_stages===6&&scope.old_module_count===1&&scope.targets.length===2&&eq(scope.targets.map(t=>t.endpoints.length),[4,2]),"Fixed two/six/six/one scope.");
 check("scope.core-inactive",coreScope.status==="UNFROZEN"&&coreScope.source_commit===null&&["activation_base","root_control_review","independent_control_review"].every(k=>coreScope[k]===null),"Immutable executable core begins without approval or activation bindings.");
 check("scope.current-inactive",scope.status==="UNFROZEN"&&scope.source_commit===c.core&&["activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null),"Final documentary scope binds the actual core and remains inactive.");
 check("descriptor.actual",H.sha256(canon(scope.targets))===c.descriptor&&ctrl.includes('TARGET_DESCRIPTOR_SHA="'+c.descriptor+'"')&&contract.target_descriptor_sha256===c.descriptor,"Actual sorted ASCII target descriptor.");
 const fullpin=pin(get("current","FULL_TYPE_INVENTORY.json")),inputPins=JSON.parse(ctrl.match(/INPUT_PINS=(\{[\s\S]*?\n\})\n/)[1]);
 check("full-types.input-pin",inputPins["FULL_TYPE_INVENTORY.json"].bytes===fullpin.bytes&&inputPins["FULL_TYPE_INVENTORY.json"].sha256===fullpin.sha256,"Corrected explicit existential type is bound to the executable input.");
 check("contract.standard",contract.required_schema===prior.schema&&contract.required_status===prior.status&&contract.reviewed_commit===c.core&&contract.source_snapshot===c.core&&contract.new_module_count===2&&contract.new_endpoint_count===6&&contract.new_native_stages===6&&contract.old_module_count===1&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0,"Unchanged exact six-role parser contract.");
 function patch(start,ps,reverse){const out=JSON.parse(JSON.stringify(start));let guards=true;for(const p of reverse?[...ps].reverse():ps){let node=out;for(const key of p.path.slice(0,-1))node=node[key];const key=p.path.at(-1),bp=reverse?p.after_present:p.before_present,ap=reverse?p.before_present:p.after_present,bv=reverse?p.after:p.before,av=reverse?p.before:p.after,present=Object.prototype.hasOwnProperty.call(node,key);guards=guards&&present===bp&&(!bp||eq(node[key],bv));if(ap)node[key]=JSON.parse(JSON.stringify(av));else delete node[key];}return {out,guards};}
 check("metadata.inventory",md.files.length===12&&md.files.reduce((n,x)=>n+x.patches.length,0)===44,"Exact twelve-file, forty-four-field retry delta.");
 for(const d of md.files){const name=d.path.slice(c.prefix.length+1),bt=JSON.stringify(d.before_value,null,2)+"\n",at=JSON.stringify(d.after_value,null,2)+"\n",bp=pin(bt),ap=pin(at),be=I.baseline_directory.find(x=>x.name===name),ae=I.core_directory.find(x=>x.name===name),f=patch(d.before_value,d.patches,false),r=patch(d.after_value,d.patches,true);
 check("metadata.frames."+name,match(bp,d.before)&&match(ap,d.after)&&bp.git_blob===be.sha&&bp.bytes===be.size&&ap.git_blob===ae.sha&&ap.bytes===ae.size,"Independently serialized ordered before/after frames authenticate exact actual retired/core Git objects.");
 check("metadata.inverse."+name,f.guards&&r.guards&&eq(f.out,d.after_value)&&eq(r.out,d.before_value),"All field guards and whole semantic forward/inverse frames pass.");
 if(I.core[name])check("metadata.readback."+name,at===I.core[name].content,"Reconstructed frame equals independently fetched complete core text.");
 }
 const sd=J("current","R1_SCOPE_DELTA.json"),sf=patch(sd.before_value,sd.patches,false),sr=patch(sd.after_value,sd.patches,true);
 check("scope.actual-frozen-origin",JSON.stringify(sd.before_value,null,2)+"\n"===I.baseline_scope.content&&eq(sd.after_value,coreScope)&&sf.guards&&sr.guards&&eq(sf.out,coreScope)&&eq(sr.out,sd.before_value),"Exact retired frozen scope is recovered, not a guessed unfrozen baseline.");
 return {checks,canon,eq,pin,match,patch,scope,coreScope,contract,inventory};
}
function verifyRetryBindings(I,H,A){
 const checks=[],check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail}),{eq,match,pin,patch}=A,c=I.cfg,scope=A.scope,types=[],raw=n=>I.current[n].content;
 for(let i=0;i<2;i++){
  const t=scope.targets[i],e=I.expected_targets[i],s=raw(t.source_path.slice(c.prefix.length+1)),a=raw(t.audit_path.slice(c.prefix.length+1)),peerText=raw(t.original_source_review.local_file),peer=JSON.parse(peerText);
  check("target."+i+".selection",t.module===e.module&&eq(t.endpoints,e.endpoints)&&eq(t.imports,e.imports)&&t.explicit_imported_types===e.endpoints.length&&t.source_or_audit_edited===false,"Exact target, import and endpoint order.");
  for(const [role,txt] of [["source",s],["audit",a]]){const p=pin(txt),r=e[role];check("target."+i+"."+role+".pair",t[role+"_origin_commit"]===r.commit&&r.commit==="ac73eaaf7c8555e4b4a88f852ce2cf8834cb36ba"&&t[role+"_origin_path"]===r.path&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]&&match(p,r),"Current paired role and all byte identities.");check("target."+i+"."+role+".peer",eq(peer[role],r)&&peer[role].git_blob_sha1===p.git_blob,"Genuine reviewer exact role.");}
  const rp=t.original_source_review;
  check("target."+i+".genuine-peer",peerText===I.peers[e.name].content&&rp.commit===e.review.commit&&rp.path===e.review.path&&match(pin(peerText),e.review)&&match(pin(peerText),rp),"New actual genuine report copied verbatim.");
  check("target."+i+".peer-contract",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===e.source.commit&&peer.module===e.module&&eq(peer.endpoints,e.endpoints)&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true,"Current full source/API report, native pending.");
  const pubs=[...s.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)([\s\S]*?)(?=:= by)/gm)],audits=[...a.matchAll(/^example\b([\s\S]*?)(?=:= by)/gm)];
  check("target."+i+".inventory",pubs.length===e.endpoints.length&&audits.length===pubs.length&&eq(pubs.map(x=>e.module+"."+x[1]),e.endpoints),"All endpoints have full imported examples.");
  for(let j=0;j<pubs.length;j++){const ep=e.endpoints[j],p=pubs[j][2],q=audits[j][1],iv=A.inventory.modules[i];check("full-type."+ep,p.trim()===q.trim()&&p.trim()===e.full_public_types[ep]&&q.trim()===e.full_expanded_types[ep]&&p===iv.raw_public_types[ep]&&q===iv.raw_expanded_types[ep]&&p.trim()===iv.full_public_types[ep]&&q.trim()===iv.full_expanded_types[ep],"Full types match unchanged strip() parser; both raw spans match separate inventories.");types.push({endpoint:ep,raw_source_bytes:pin(p).bytes,raw_audit_bytes:pin(q).bytes,raw_equal:p===q,trimmed_bytes:pin(p.trim()).bytes,trimmed_sha256:pin(p.trim()).sha256});}
  check("target."+i+".imports",eq([...s.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),e.imports)&&eq([...a.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),[e.module]),"No added dependency.");
  check("target."+i+".axioms",eq(t.source_axiom_resolved_endpoints,e.endpoints)&&eq(t.audit_axiom_commands,e.endpoints)&&t.source_axiom_namespace===e.module,"Complete endpoint axiom sets retained.");
 }
 check("global.unchanged",raw("sources/Actual196OuterOneGlobal.lean.txt")===I.prior_files["sources/Actual196OuterOneGlobal.lean.txt"].content&&raw("sources/GlobalImportedAudit.lean.txt")===I.prior_files["sources/GlobalImportedAudit.lean.txt"].content,"Global source/full2 audit bytes unchanged.");
 for(const n of ["original92-actual-evidence.tar.gz","original-foundation-acceptance.json","original92_SHA256SUMS.json","original_provider.py","minimal-dependency-closure.json"]){const x=I.baseline_directory.find(x=>x.name===n),y=I.core_directory.find(x=>x.name===n);check("original.metadata-only."+n,x.sha===y.sha&&x.size===y.size,"Original Git object unchanged, body unread.");}
 const fd=I.final_delta,names=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json"];
 check("final.inventory",fd.files.length===5&&fd.files.reduce((n,x)=>n+x.patches.length,0)===11,"Five documentary files, eleven fields.");
 for(const d of fd.files){const n=d.path.slice(c.prefix.length+1),before=JSON.parse(I.core[n].content),after=JSON.parse(I.current[n].content),f=patch(before,d.patches,false),r=patch(after,d.patches,true);check("final.frame."+n,names.includes(n)&&match(pin(I.core[n].content),d.before)&&match(pin(I.current[n].content),d.after)&&eq(before,d.before_value)&&eq(after,d.after_value),"Exact actual core/final metadata identities.");check("final.inverse."+n,f.guards&&r.guards&&eq(f.out,after)&&eq(r.out,before),"Whole forward/inverse metadata bindings.");}
 const bc=I.comparisons.baseline_core_compare,cf=I.comparisons.core_binding_compare,ff=I.comparisons.binding_final_compare;
 check("lineage.core-parent",I.git.core_git.parents.length===1&&I.git.core_git.parents[0].sha===c.baseline,"Retired failed packet is sole core parent.");
 check("lineage.core-delta",bc.files.length===25&&bc.files.filter(x=>x.status==="modified").length===17&&bc.files.filter(x=>x.status==="added").length===8&&bc.files.every(x=>x.filename.startsWith(c.prefix+"/")&&!x.filename.includes("/evidence/")&&!x.filename.endsWith(c.workflow)&&!x.filename.includes("original92")&&!x.filename.includes("original-foundation")&&!x.filename.includes("original_provider")),"Exact 17 modified/8 added paths; no workflow/original object/result edits.");
 check("lineage.final-documents",cf.files.length===7&&cf.files.every(x=>x.status==="modified")&&eq(cf.files.map(x=>x.filename.slice(c.prefix.length+1)).sort(),[...names,"CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort())&&ff.files.length===1&&ff.files[0].status==="modified"&&ff.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json","Only documentary bindings and receipt follow.");
 check("lineage.parents",I.git.binding_git.parents[0].sha===c.core&&I.git.final_git.parents[0].sha===c.binding,"Exact immutable final parent chain.");
 return {checks,type_details:types};
}
function runIndependentRetryReview(input,U,G){
 const H={pin:s=>pinText(s,U,G),sha256:s=>U.sha256(U.utf8encode(s))};
 const a=verifyRetry(input,H,pythonRegions),b=verifyRetryBindings(input,H,a),checks=[...a.checks,...b.checks];
 return {checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,type_details:b.type_details};
}

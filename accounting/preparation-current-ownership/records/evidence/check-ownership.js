return (function verifyOwnership(H,I){
 const checks=[],models=[];
 function same(a,b){if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>same(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));}
 const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const old=I.before_bootstrap,raw=I.after_bootstrap;
 ck("two exact replacements",raw===old.replace("ASSEMBLY_FENCE = 23\n","ASSEMBLY_FENCE = 24\n").replace("TRANSPORT_FENCE = 25\n","TRANSPORT_FENCE = 26\n"));
 const different=[];for(let i=0;i<old.length;i++)if(old[i]!==raw[i])different.push(i);
 ck("two changed bytes only",same(different,[506,527])&&H.pin(raw).bytes===62695&&H.pin(old).bytes===62695);
 ck("all47 declarations literal",raw.slice(raw.indexOf("class NoRedirect"))===old.slice(old.indexOf("class NoRedirect")));
 ck("46functions oneclass",[...raw.matchAll(/^def /gm)].length===46&&[...raw.matchAll(/^class /gm)].length===1);
 ck("current typed owner guards literal",raw.includes('type(owner.get("fence")) is int')&&raw.includes('owner["fence"]==ASSEMBLY_FENCE')&&raw.includes('type(owner.get("transport_fence")) is int')&&raw.includes('owner["transport_fence"]==TRANSPORT_FENCE'));
 for(const p of I.correspondence.pairs){
  for(const which of ["before","after"])ck((p.label??"bootstrap")+" "+which+" whole",pinEq(H.pin(p[which].complete_utf8),p[which].identity));
  function apply(t,spans,direction){for(let i=spans.length-1;i>=0;i--){const s=spans[i],at=s.before_offset_utf16;ck((p.label??"bootstrap")+" "+direction+" span"+i,t.slice(at,at+s.remove_utf8.length)===s.remove_utf8);t=t.slice(0,at)+s.insert_utf8+t.slice(at+s.remove_utf8.length);}return t;}
  ck((p.label??"bootstrap")+" forward",apply(p.before.complete_utf8,p.forward_spans,"forward")===p.after.complete_utf8);
  ck((p.label??"bootstrap")+" inverse",apply(p.after.complete_utf8,p.inverse_spans,"inverse")===p.before.complete_utf8);
  if(p.json_operations){const v=JSON.parse(p.after.complete_utf8),beforeDoc=JSON.parse(p.before.complete_utf8);const original=keys=>{let q=beforeDoc;for(const k of keys)q=q[k];return q;};for(const op of [...p.json_operations].reverse()){let q=v;for(const k of op.path.slice(0,-1))q=q[k];const k=op.path.at(-1);ck(p.label+" scoped operation "+JSON.stringify(op.path),same(q[k],op.after));if(op.existed){ck(p.label+" scoped before "+JSON.stringify(op.path),same(original(op.path),op.before));q[k]=JSON.parse(JSON.stringify(original(op.path)));}else delete q[k];}ck(p.label+" byte-exact JSON inverse",JSON.stringify(v,null,2)+"\n"===p.before.complete_utf8);}
 }
 const before=I.before_metadata,after=I.after_metadata,bp=H.pin(raw);
 const c=after.contract.value,r=after.recipe.value,m=after.manifest.value;
 for(const [n,p]of [["contract existing",c.existing_source.bootstrap_template],["contract controller",c.hosted_controls.exactly_three_files[1].template],["recipe",r.known_template.bootstrap],["manifest",m.files["controls/account-and-render.bootstrap.fixed.py"]],["preparation",m.preparation_action.bootstrap]])ck("current bootstrap "+n,pinEq(p,bp));
 ck("contract propagation",pinEq(r.contract,after.contract.identity)&&pinEq(r.focused_capture_retention_successor.contract,after.contract.identity)&&pinEq(m.files["runtime-contract.json"],after.contract.identity)&&pinEq(m.preparation_action.contract,after.contract.identity));
 ck("recipe propagation",pinEq(m.files["templates/instantiation.recipe.json"],after.recipe.identity)&&pinEq(m.preparation_action.recipe,after.recipe.identity));
 for(const [name,v]of Object.entries({contract:c,recipe:r,manifest:m})){
  const s=v.focused_capture_retention_successor;
  ck(name+" current fences",s.fixed.assembly_fence===24&&s.fixed.transport_fence===26);
  ck(name+" whole source",pinEq(s.current_bootstrap,bp));
  ck(name+" all actuals null",Object.values(s.actuals).every(x=>x===null)&&v.current_ownership_successor.actual_authority===null&&v.current_ownership_successor.actual_runtime===null);
  ck(name+" literal data/worker/resource/capture predicates",same(s.fixed.data,before[name].focused_capture_retention_successor.fixed.data)&&same(s.fixed.plan,before[name].focused_capture_retention_successor.fixed.plan)&&same(s.fixed.worker_packet,before[name].focused_capture_retention_successor.fixed.worker_packet)&&same(s.limits,before[name].focused_capture_retention_successor.limits)&&same(s.capture,before[name].focused_capture_retention_successor.capture)&&same(s.budgets,before[name].focused_capture_retention_successor.budgets));
  ck(name+" no historical blanket replace",same(v.capacity_profile?.preserved_cc1a_current_source_context,before[name].capacity_profile?.preserved_cc1a_current_source_context));
  ck(name+" explicit predecessor fixture",v.current_ownership_successor.historical_fixture_subject.subject_bootstrap.git_blob==="de70407b4c93143f295955de7a8eb20b7e80c448"&&v.current_ownership_successor.historical_fixture_subject.actual_Python===null);
 }
 ck("20fixture unchanged",H.pin(I.fixtures).git_blob==="4a3f0deedfcea2525278e1089727c7aeb81ba598"&&[...I.fixtures.matchAll(/^    def test_/gm)].length===20);
 ck("historical source guard unchanged",I.fixtures.includes('"bootstrap":"1531bdf2d043a2aee8ed2d5451254886059a008a35e8953d32edaa6447433da0"')&&I.fixtures.includes('"ASSEMBLY_FENCE":23,"TRANSPORT_FENCE":25'));
 ck("historical recipe operand exact",r.new_source_fixture_plan.argv[4]==="<exact-retained-de704-capture-bootstrap-f23-f25>"&&r.new_source_fixture_plan.subject_bootstrap.git_blob==="de70407b4c93143f295955de7a8eb20b7e80c448"&&same(r.new_source_fixture_plan,r.focused_capture_retention_successor.source_fixture_plan));
 ck("workflow unchanged",H.pin(I.workflow).git_blob==="ac9fbfd7d95a0721eb1e198be757b8b50b6f3b23");
 ck("workflow reads actual constants",I.workflow.includes('owner["fence"] == literals["ASSEMBLY_FENCE"]')&&I.workflow.includes('owner["transport_fence"] == literals["TRANSPORT_FENCE"]'));
 for(const [path,x]of Object.entries(I.templates))ck("unchanged template "+path,pinEq(H.pin(x.raw),x.identity));
 const a=JSON.parse(I.templates["controls/activation.template.json"].raw);
 ck("no actual activation",a.enabled===false&&a.owner.fence===null&&a.owner.transport_fence===null&&a.execution_authority===null);
 ck("exact worker packet",H.pin(I.worker).git_blob==="07a11e0123764aef29825d40dd16209f5f8a5297");
 const w=JSON.parse(I.worker);ck("14 worker files plus one manifest",w.records.length===15&&w.records.filter(x=>x.path!=="source-manifest.json").length===14);
 const wm=JSON.parse(w.records.find(x=>x.path==="source-manifest.json").complete_utf8);
 ck("14 runtime manifest file rows",Object.keys(wm.files).length===14);
 for(const x of w.records.filter(x=>x.path!=="source-manifest.json"))ck("runtime manifest matches "+x.path,pinEq(wm.files[x.path],x));
 for(const x of w.records)ck("worker complete "+x.path,pinEq(H.pin(x.complete_utf8),x));
 for(const [suffix,count]of [["test_union_accounting.py",20],["test_checkpoint_output_accounting.py",16]]){const x=w.records.find(x=>x.path.endsWith(suffix));ck("required methods "+suffix,!!x&&[...x.complete_utf8.matchAll(/^\s+def test_/gm)].length===count);}
 const int=value=>({pytype:"int",value}),f=value=>({pytype:"float",value}),s=value=>({pytype:"str",value}),bool=value=>({pytype:"bool",value});
 const base={pytype:"dict",executor:"301",assembly:int(24),transport:int(26),publication_owner:"owned-fixture"};
 function guard(v){return !!(v&&v.pytype==="dict"&&v.executor==="301"&&v.assembly?.pytype==="int"&&v.assembly.value===24&&v.transport?.pytype==="int"&&v.transport.value===26&&typeof v.publication_owner==="string"&&v.publication_owner.length);}
 const cases=[["24/26",base,true],["23/25",{...base,assembly:int(23),transport:int(25)},false],["24/25",{...base,transport:int(25)},false],["23/26",{...base,assembly:int(23)},false],["25/27",{...base,assembly:int(25),transport:int(27)},false],["negative",{...base,assembly:int(-1)},false],["zero",{...base,transport:int(0)},false],["float24",{...base,assembly:f(24)},false],["string24",{...base,assembly:s("24")},false],["boolean",{...base,transport:bool(true)},false],["missing",{...base,assembly:null},false],["notdict",{...base,pytype:"list"},false],["other owner",{...base,executor:"300"},false],["empty publisher",{...base,publication_owner:""},false]];
 for(const [name,input,expected]of cases){const actual=guard(input);models.push({name,input,actual,expected,pass:actual===expected,qualification:"Explicit Python-type-tagged JavaScript guard model only; no Python execution, genuine authority or runtime."});}
 const failures=checks.filter(x=>!x.pass),mf=models.filter(x=>!x.pass);
 return {schema:"p196.preparation.current-ownership.author-evidence.v1",status:failures.length||mf.length?"FAIL":"PASS",author_task:"/root/union_lean_inputs",checks,models,check_count:checks.length,model_count:models.length,failures,model_failures:mf,actual_Python:null,Root_controls:null,controller:null,runtime:null};
});

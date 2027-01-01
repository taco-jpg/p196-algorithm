return function(H,inputRaw,raw){
"use strict";
const I=JSON.parse(inputRaw),checks=[],models=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(v,n)=>{if(!v)throw Error(n);checks.push(n);};
for(const[role,p]of Object.entries(I.inputs))ok(same(H.pin(raw[role]),p),"whole "+role);
const pair=JSON.parse(raw.pair),base=JSON.parse(raw.source),map=JSON.parse(raw.map);
ok(pair.schema==="p196.exact75-origin.caller-pair.v1","exact pair schema");
ok(pair.path===".github/public-p196-origin75/run_origin75.py","fixed runner path");
ok(pair.sequential_spans.length===1,"one exact span");
const a=pair.before.complete_utf8,b=pair.after.complete_utf8,s=pair.sequential_spans[0];
ok(same(H.pin(a),pair.before.identity)&&pair.before.identity.git_blob==="80c23b91cc69514b635bb37c15c7a16b5d7dfdd1","whole old runner");
ok(same(H.pin(b),pair.after.identity)&&pair.after.identity.git_blob==="6965a9397595b6c5130176b135eb59d7ff8bf811","whole new runner");
const old='and controls.name == "public-p196-maintenance" and controls.parent.name == ".github"';
const replacement='and controls.name in ("public-p196-maintenance", "public-p196-format-inspection")\n     and controls.parent.name == ".github"';
ok(s.before===old&&s.after===replacement,"literal two-name predicate only");
ok(a.indexOf(old)===s.offset&&a.indexOf(old,s.offset+1)===-1,"unique exact old span");
ok(a.slice(0,s.offset)+replacement+a.slice(s.offset+old.length)===b,"complete forward");
ok(b.slice(s.offset,s.offset+replacement.length)===replacement,"new inverse preimage");
ok(b.slice(0,s.offset)+old+b.slice(s.offset+replacement.length)===a,"complete inverse");
ok(a.slice(0,s.offset)===b.slice(0,s.offset),"all prior bytes literal");
ok(a.slice(s.offset+old.length)===b.slice(s.offset+replacement.length),"all later bytes literal");
ok(pair.after.identity.bytes-pair.before.identity.bytes===40,"only40 added bytes");
ok(base.fixture_installation.root===".github/public-p196-origin75","fixed origin75 directory");
ok(same(base.fixture_installation.runner,pair.before.identity)||same(base.fixture_installation.runner?.identity,pair.before.identity),"prior installation exact runner");
const argv=base.fixture_installation.command;
ok(argv.length===7&&same(argv.slice(0,4),["python3","-I","-B","-c"])&&argv[4]===a,"literal inline runner caller");
ok(argv[5]==="<external-evidence>"&&argv[6]==="<public-controls>","unchanged placeholder arguments");
ok(base.fixture_installation.stage==="origin75-profile12"&&base.fixture_installation.critical===true,"critical exact12 stage");
ok(map.files.length===18&&map.file_count===18&&map.total_bytes===642843,"unchanged18 input accounting");
ok(map.expected_cases===12&&map.new_cases===12&&map.literal_predecessor_cases===0,"separate actual12 domain");
for(const f of map.files){const found=base.fixture_installation.files.find(x=>x.path===f.path);ok(found!==undefined&&same(found.identity,f.identity),"literal fixture "+f.path);}
const methodNames=[...raw.tests.matchAll(/^    def (test\d+_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
ok(methodNames.length===12&&new Set(methodNames).size===12,"all12 whole methods unchanged");
for(const m of methodNames)ok(b.includes(m),"literal expected ID "+m);
for(const snippet of [
'output = Path(sys.argv[1]).resolve(strict=True)',
'controls = Path(sys.argv[2]).resolve(strict=True)',
'need(output.is_dir() and not output.is_relative_to(repo)',
'and controls.parent.name == ".github"',
'fixture_controls = controls.parent / "public-p196-origin75"',
'MAX_REPORT = 4194304',
'MAX_INPUT = 1048576'
])ok(b.includes(snippet),"retained guard "+snippet);
const predicate=(outside,parent,name)=>outside&&parent===".github"&&["public-p196-maintenance","public-p196-format-inspection"].includes(name);
for(const name of ["public-p196-maintenance","public-p196-format-inspection"]){ok(predicate(true,".github",name),"reviewed caller "+name);models.push({name:"valid reviewed basename "+name,pass:true,scope:"JavaScript Boolean/string model only, not Path/Python execution"});}
for(const name of ["public-p196-origin75","public-p196-unittests","public-p196-format-inspection-other","public-p196-maintenance/../public-p196-format-inspection","../public-p196-maintenance","",null,75]){ok(!predicate(true,".github",name),"other basename refusal "+String(name));models.push({name:"refuse other basename "+String(name),pass:true,scope:"String-domain model only"});}
for(const name of ["public-p196-maintenance","public-p196-format-inspection"]){ok(!predicate(false,".github",name),"external evidence still required "+name);ok(!predicate(true,"github",name),"exact .github parent still required "+name);}
return JSON.stringify({schema:"p196.exact75-origin.caller-checks.v1",status:"PASS_SOURCE_ONLY",conditions:checks.length,qualified_Javascript_models:models.length,checks,models,old_runner:pair.before.identity,new_runner:pair.after.identity,source:I.inputs.source,tests:I.inputs.tests,map:I.inputs.map,changed_spans:1,changed_bytes:40,unchanged_inputs:18,unchanged_input_bytes:642843,unchanged_cases:12,accepted_control_roots:["public-p196-maintenance","public-p196-format-inspection"],fixed_fixture_directory:"public-p196-origin75",actual_Python:null,Root_selection:null,origin_admission:null,original_endpoint_requests:0,ref_updates:0,qualification:"Exact caller predicate source/inverse only. Path resolution and the same-job real12 report remain actual runtime requirements. Existing701/21/487 source proof and all old guards are carried unchanged."},null,2)+"\n";
};
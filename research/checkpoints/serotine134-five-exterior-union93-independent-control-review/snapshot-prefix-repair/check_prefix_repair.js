function checkFivePrefixRepair(I,H){
 const checks=[],models=[],c=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})}),stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x,eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const old=I.baseline,current=I.current,pin=s=>H(s);
 const before='str(relative(origin["path"])).startswith("research/checkpoints/actual196-eight-exterior-native-preparation/")',after='str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")';
 c("actual retired parent",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.retirement_metadata.sha&&I.retirement_metadata.sha==="f9f0fc023b94713c08aa1613de8035c510c055cb");
 c("reader one-frame forward inverse",old.reader.split(before).length===2&&current.reader.split(after).length===2&&old.reader.replace(before,after)===current.reader&&current.reader.replace(after,before)===old.reader);
 c("reader exact expected pin",eq(pin(current.reader),I.expected_reader_pin)&&pin(current.reader).bytes===12748);
 const row=s=>s.match(/ "git_origin_cache\.py": \{[\s\S]*?\n \}/)?.[0],oldRow=row(old.controller),newRow=row(current.controller);
 c("controller one pin-row inverse",oldRow&&newRow&&old.controller.replace(oldRow,newRow)===current.controller&&current.controller.replace(newRow,oldRow)===old.controller);
 const embedded=s=>JSON.parse(s.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]),oldPins=embedded(old.controller),newPins=embedded(current.controller);
 c("all three embedded pins match",eq(newPins["git_origin_cache.py"],pin(current.reader)));
 c("other embedded pins unchanged",eq({...newPins,"git_origin_cache.py":oldPins["git_origin_cache.py"]},oldPins));
 c("controller exact expected pin",eq(pin(current.controller),I.expected_controller_pin));
 const blocks=s=>{const a=[...s.matchAll(/^(?:def|class) (\w+)[^\n]*\n/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 const ob=blocks(old.controller),nb=blocks(current.controller);
 c("same28 controller callable names",Object.keys(ob).length===28&&eq(Object.keys(ob),Object.keys(nb)));
 for(const n of Object.keys(ob))c("unchanged controller callable "+n,ob[n]===nb[n]);
 const cachePrefix=current.reader.match(/^CACHE_PREFIX = "([^"]+)"$/m)?.[1],packagePrefix=cachePrefix?.slice(0,cachePrefix.lastIndexOf("/"))+"/",binding=JSON.parse(current.cache_binding),manifestOrigin=binding.manifest_origin;
 c("cache prefix exact FIVE",cachePrefix===I.prefix+"/origin-cache"&&cachePrefix===binding.cache_prefix);
 c("snapshot full identity guards retained",current.reader.includes('origin["commit"] == self.snapshot_commit')&&current.reader.includes('and {key: origin[key] for key in ("bytes", "sha256", "git_blob")} == manifest_pin'));
 c("all mapped data unchanged",current.cache_binding===old.cache_binding&&eq(current.cache_manifest_pin,old.cache_manifest_pin)&&current.cache_subtree_sha===old.cache_subtree_sha);


 const cases=[["old guard rejects actual FIVE",manifestOrigin.path,"research/checkpoints/actual196-eight-exterior-native-preparation/",false],["new guard accepts actual FIVE",manifestOrigin.path,packagePrefix,true],["reject EIGHT","research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",packagePrefix,false],["reject unrelated","research/checkpoints/unrelated/GIT_ORIGIN_CACHE_MANIFEST.json",packagePrefix,false],["reject sibling suffix",packagePrefix.slice(0,-1)+"-sibling/GIT_ORIGIN_CACHE_MANIFEST.json",packagePrefix,false],["same subdirectory semantics",packagePrefix+"nested/GIT_ORIGIN_CACHE_MANIFEST.json",packagePrefix,true],["proper slash required",packagePrefix.slice(0,-1),packagePrefix,false]];
 for(const[name,path,prefix,want]of cases){const actual=path.startsWith(prefix),passed=actual===want;models.push({name,path,prefix,expected:want,actual,passed});c("canonical-path prefix model "+name,passed);}
 const scan=[];
 for(const[file,body]of [["git_origin_cache.py",current.reader],["prepare_five_union93_gate.py",current.controller]]){const matches=body.split("\n").map((text,i)=>({line:i+1,text})).filter(x=>/\bEIGHT\b|eight[-_]|actual196-eight|prepare_eight|research-serotine95-eight/.test(x.text));scan.push({file,matches});}
 c("no stale executable EIGHT path prefix",!current.reader.includes("actual196-eight-exterior")&&!current.controller.includes("actual196-eight-exterior")&&!current.controller.includes("research-serotine95-eight"));
 c("remaining EIGHT names are fixed APIs",scan[0].matches.length===0&&scan[1].matches.length===3&&scan[1].matches.every(x=>x.text.includes("actual196_eight_thirteen_five")||x.text.includes("p196-eight-existing-git2-restoration-plan-v1")));
 c("FIVE source/workflow paths",current.controller.includes('SOURCE_PACKET="'+I.prefix+'"')&&current.controller.includes('WORKFLOW=".github/workflows/research-serotine95-five-exterior-union93.yml"'));
 const scope=JSON.parse(current.scope),oldScope=JSON.parse(old.scope),contract=JSON.parse(current.contract),oldContract=JSON.parse(old.contract);
 c("exact prepared scope retained",eq(scope,oldScope)&&scope.status==="PREPARED_INACTIVE"&&scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.old_module_count===93&&scope.new_native_stages===15);
 c("current controls await freeze",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 c("workflow unchanged",current.workflow===old.workflow);
 c("current24-role contract binds repair core",contract.reviewed_commit===I.core_metadata.sha&&contract.source_identity_binding_pending===false&&Object.keys(contract.roles).length===24);
 for(const[role,p]of Object.entries(contract.roles)){if(role==="controller")c("current role controller",eq({...pin(current.controller),path:p.path},p));else if(role==="origin_cache_adapter")c("current role reader",eq({...pin(current.reader),path:p.path},p));else c("unchanged role "+role,eq(p,oldContract.roles[role]));}
 c("runtime review requirements unchanged",contract.required_report_schema===oldContract.required_report_schema&&contract.required_status===oldContract.required_status&&eq(contract.required_literals,oldContract.required_literals)&&eq(contract.freeze_fields,oldContract.freeze_fields));
 c("saved failure is zero-native and closed",I.failure_access.native_job_metadata.preflight==="failure"&&I.failure_access.native_job_metadata.restoration==="skipped"&&I.failure_access.native_job_metadata.native==="skipped"&&I.failure_access.original_terminal.state==="CLOSED_SPENT1"&&I.failure_access.saved_parser.state==="CLOSED_SPENT1"&&I.failure_access.saved_parser.result.checks_passed===77&&I.failure_access.saved_parser.result.checks_failed===0);

 const mods=I.actual_core_delta.filter(x=>x.status==="modified").map(x=>x.path.slice(I.prefix.length+1)).sort();
 c("actual core exactly23 additions and5 modifications",I.actual_core_delta.length===28&&I.actual_core_delta.filter(x=>x.status==="added").length===23&&eq(mods,["CONTROL_REVIEW_CONTRACT.json","CURRENT_FILE_PINS.json","READINESS.json","git_origin_cache.py","prepare_five_union93_gate.py"].sort())&&I.actual_core_delta.every(x=>x.path.startsWith(I.prefix+"/")));
 c("actual24 role leaves retain mode type blob size",I.actual_role_leaves.length===24&&I.actual_role_leaves.every(({role,pin:p,entry:e})=>e&&e.type==="blob"&&e.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes&&eq(p,contract.roles[role])));
 let treeSha=I.core_metadata.tree.sha,chainOK=true;for(const p of I.actual_core_path){chainOK=chainOK&&p.parent_tree===treeSha&&p.entry.type==="tree"&&p.entry.mode==="040000";treeSha=p.entry.sha;}
 c("actual core prefix tree chain",chainOK&&treeSha===I.actual_core_subtree_sha);
 c("actual binding sole source parent",I.binding_metadata.parents.length===1&&I.binding_metadata.parents[0].sha===I.core_metadata.sha);
 c("binding13 documentary paths only",I.actual_binding_delta.length===13&&I.actual_binding_delta.filter(x=>x.status==="added").length===10&&I.actual_binding_delta.filter(x=>x.status==="modified").every(x=>["CONTROL_REVIEW_CONTRACT.json","CURRENT_REVISION.json","READINESS.json"].includes(x.path.slice(I.prefix.length+1)))&&I.actual_binding_delta.every(x=>x.path.startsWith(I.prefix+"/")));
 c("author final sole binding parent and exact receipt",I.author_final_metadata.parents.length===1&&I.author_final_metadata.parents[0].sha===I.binding_metadata.sha&&I.author_final_delta.length===1&&I.author_final_delta[0].status==="added"&&I.author_final_delta[0].path===I.prefix+"/snapshot_prefix_repair/PUBLICATION_READBACK.json"&&I.author_final_delta[0].after.sha===I.author_receipt_pin.git_blob&&I.author_final_delta[0].after.size===I.author_receipt_pin.bytes);
 const root=JSON.parse(I.root_report);
 c("Root current report whole pin and current source",eq(pin(I.root_report),I.root_report_pin)&&root.reviewed_commit===I.core_metadata.sha&&root.checks_passed===66&&root.checks_failed===0&&root.status===contract.required_status);
 c("Root24 roles exact and reviewer distinct",Object.entries(contract.roles).every(([role,p])=>eq(root[role],p))&&root.reviewer==="Root95 /root"&&root.reviewer!=="R134 /root/verification_access");
 c("Root report actual linear ancestry and ten additions",I.root_metadata.parents.length===1&&I.root_metadata.parents[0].sha===I.author_final_metadata.sha&&I.root_delta.length===10&&I.root_delta.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/control-reviews/root95-prefix-repair/"))&&I.root_delta.some(x=>x.path.endsWith("/CONTROL_REVIEW.json")&&x.after.sha===I.root_report_pin.git_blob));
 const failed=checks.filter(x=>!x.passed);return{schema:"p196-five-prefix-current-independent-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,models,scan,qualification:"Narrow current repair checks. Historical800 and author checks are not rerun or counted. Prefix models use canonical string spellings, not Python or native execution."};
}

function reviewNineFourIntakeControls(I,U,G){
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>stable(a)===stable(b);
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},match=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const files=I.files,prep=JSON.parse(files["PREPARATION.json"].content),delta=JSON.parse(files["SOURCE_DELTA.json"].content),deps=JSON.parse(files["DEPENDENCIES.json"].content),E=JSON.parse(files["EXPECTED.json"].content),F=JSON.parse(files["INTAKE_INPUTS.json"].content),desc=JSON.parse(files["RESTORATION_DESCRIPTOR_PENDING.json"].content),receipt=JSON.parse(files["PUBLICATION_READBACK.json"].content);
C("fixed reviewed core",I.core==="f6b1a66f12e1f27c81d2a0378295230e48dff25d"&&prep.core===I.core);
C("fixed final",I.final==="d98ee6ca1cec8469b156d78e536cfd52429dd418");
C("sixteen actual files",Object.keys(files).length===16&&I.directory.length===16);
for(const meta of I.directory){const f=files[meta.name],p=f&&pin(f.content);C("actual file "+meta.name,!!p&&p.bytes===meta.size&&p.git_blob===meta.sha&&f.sha===meta.sha);}
for(const h of deps.unchanged_helpers){const f=I.helpers[h.name];C("unchanged actual helper "+h.name,!!f&&f.sha===h.git_blob&&match(pin(f.content),h));}
C("exact three helpers",eq(deps.unchanged_helpers.map(h=>h.name),["evidence_utilities.js","streaming_digests.js","pako_inflate.min.js"]));
for(const[n,p]of Object.entries(deps.current_files))C("complete declared current role "+n,match(pin(files[n].content),p)&&files[n].sha===p.git_blob);
C("five complete source deltas",delta.changes.length===5&&eq(delta.changes.map(x=>x.operations.length),[6,9,17,18,6]));
for(const d of delta.changes){
const actual=I.baselines[d.file];C("actual baseline identity "+d.file,!!actual&&actual.sha===d.baseline.git_blob&&match(pin(actual.content),d.baseline));
C("whole actual before "+d.file,d.before_text===actual.content);
let text=actual.content;
for(const op of d.operations){const n=text.split(op.before).length-1;C("forward occurrence "+d.file+"/"+op.id,n===op.count);text=text.split(op.before).join(op.after);}
C("whole exact reproduction "+d.file,text===files[d.file].content&&match(pin(text),d.current));
for(const op of d.operations.slice().reverse()){C("inverse occurrence "+d.file+"/"+op.id,text.split(op.after).length-1===op.count);text=text.split(op.after).join(op.before);}
C("whole exact inverse "+d.file,text===actual.content);
let syntax=true;try{new Function(files[d.file].content);}catch(_){syntax=false;}C("syntax only "+d.file,syntax);
C("no external operation "+d.file,!/\b(?:fetch|eval|require|exec|spawn)\s*\(|\btools\s*\./.test(files[d.file].content));
}

for(const[k,f]of Object.entries(F).filter(([k])=>k.endsWith("File"))){
const p=pin(f.content),a=I.actualFiles[k],m=I.actualMetadata[f.path];
C("embedded complete identity "+k,p.bytes===f.bytes&&p.sha256===f.sha256&&p.git_blob===f.git_blob&&f.api_git_blob===f.git_blob);
C("independent actual binding "+k,a? a.content===f.content&&a.sha===f.git_blob : !!m&&m.sha===f.git_blob&&m.size===p.bytes);
}
for(const[n,f]of Object.entries(F.transportApiFiles)){const p=pin(f.content),m=I.actualMetadata[f.path];C("saved transport API "+n,!!m&&m.sha===f.api_git_blob&&p.git_blob===m.sha&&p.bytes===m.size&&p.sha256===f.sha256);}
C("fixed original identity",E.run===51948507121&&E.job===160614847057&&E.head==="acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd"&&E.artifact===17912007860);
C("fixed whole archive",E.archiveBytes===7573863&&E.archiveSHA==="3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58");
C("fixed carrier",E.carrier_commit==="a6ba29137887546c808cbf3a32438a953c84978c"&&F.carrier.commit===E.carrier_commit&&prep.carrier.commit===E.carrier_commit);
const prior=JSON.parse(F.originalEvidenceFile.content),map=JSON.parse(F.originalMemberMapFile.content),chunks=JSON.parse(F.chunkMapFile.content),t=E.targets[0];
C("actual original transcript remains partial",prior.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&prior.checks_failed===0&&prior.transcript_valid===true&&prior.partial_acceptance_verified===true&&!prior.full_cohort_native_acceptance);
C("one actual acceptance",prior.accepted_module_count===1&&prior.accepted_endpoint_count===1&&E.targets.length===1&&t.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"&&t.index===1&&t.endpoints.length===1);
C("original partition exact",eq(E.original_partition,prior.partition)&&eq(delta.original_partition,prior.partition)&&eq(prep.partition,prior.partition));
C("all four target map keys retained",E.scope_expected.targets.length===4&&eq(E.scope_expected.targets.map(t=>t.module),[t.module,E.failed_module,...E.unattempted_modules]));
C("three actual accepted stages plus failed second",eq(t.stage_observations.concat([E.failed_stage_observation]),prior.stages)&&t.stage_observations.length===3&&prior.native_stage_count===4&&E.failed_stage_observation.name==="02-compile");
C("accepted record exact",eq(t.accepted_module,prior.accepted[0]));
C("original source exact",t.source.commit==="3990ebf4e4854bb684aa7bb8d551ddd647334afa"&&t.source.bytes===23451&&t.source.git_blob==="ffdd21cd9082da4a95adecf66e97215d4d9b4292"&&t.source.sha256==="0d1ff5715c3b430d768df201d792bf209168f5fdd10e9a82e0df29fbc63453ef");
C("original audit exact",t.audit.bytes===3461&&t.audit.git_blob==="e4e10eb8f26d2e771b35c1ca4deff816ce738134"&&t.audit.sha256==="46a0319d38d80c1ea849ced0da7d02cfab0d57a3c5c362ef944ebb9cba9654f0");
const objectPath="actual-target-files/P196/Actual196NongrowthAdjacency/NineFourteenTenTwoIncomingProfile.olean",obj=map.members[objectPath];
C("exact original object",obj.bytes===2243912&&obj.sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273"&&obj.git_blob==="03e364d6f965b2a0d3af84a42bef00894f199ecb"&&obj.crc32==="fff7e76c"&&eq(t.object,prior.accepted[0].object));
C("171/170/185/27",map.member_count===171&&map.manifest_pin_count===170&&E.expected_directory_count===171&&E.expected_carrier_files===185&&E.required_members.length===27&&E.selected_member_count===27);
C("four exact chunks",chunks.chunks.length===4&&chunks.chunks.every((x,i)=>x.index===i&&x.offset===i*2097152&&x.bytes===(i===3?1282407:2097152)));
C("no fabricated earlier count",E.actual_directory_count===null&&E.observed_uploader_file_count===null);
C("all five imports preserved",E.old_module_count===5&&E.old_source_object_files===10&&Object.keys(E.original_dependencies).length===5&&Object.entries(I.oldObjects).every(([n,p])=>eq(E.original_dependencies[n].object,p)));

const bound=files["bounded_zip_nine_fourteen.js"].content,core=files["review_nine_fourteen_original.js"].content,reader=files["nine_fourteen_intake_reader.js"].content;
C("case-specific selected limit",bound.includes('const selectedLimit=p=>p===SELECTED_OBJECT?SELECTED_OBJECT_BYTES:PART;')&&bound.includes('SELECTED_OBJECT_BYTES=2243912'));
C("fixed object identity guard",bound.includes('map.members[SELECTED_OBJECT]?.bytes===SELECTED_OBJECT_BYTES')&&bound.includes(obj.sha256)&&bound.includes('"FIXED_NINE_FOURTEEN_OBJECT"'));
C("selected limits at both boundaries",bound.includes("map.members[p].bytes<=selectedLimit(p)")&&bound.includes("e.bytes<=selectedLimit(path)"));
C("compressed/chunk bounds retained",bound.includes("map.members[p].compressed_bytes<=PART")&&bound.includes("bytes.length<=PART"));
C("full range/digest/decompression checks retained",["SELECTED_MEMBER_DIGEST","SELECTED_INFLATE_BOUND","CENTRAL_LOCAL_JOIN","COMPLETE_DIRECTORY","OVERLAPPING_ZIP_MEMBERS","TOTAL_EXPANDED_BOUND"].every(x=>bound.includes(x)));
C("single core latch retained",reader.includes('state.core_invocations===0,"SINGLE_CORE_INVOCATION"')&&reader.includes('state.core_invocations=1;state.phase="verifying";')&&reader.includes('state.phase="failed_exception"'));
C("exact partial-state core joins retained",["eq(prior.partition,E.original_partition)","eq(r.source_hashes_before,expectedSources)","eq(r.source_hashes_after,expectedSources)","eq(r.object_hashes_before,objectState)","eq(r.object_hashes_after,expectedAfter)","eq(FR.object_hashes_before,objectState)","eq(FR.object_hashes_after,objectState)"].every(x=>core.includes(x)));
C("full source/types/audit retained",["eq(publicTypes,t.full_public_types)","eq(expanded,t.full_expanded_types)","eq(publicTypes,expanded)","full_expanded_types:expanded"].every(x=>core.includes(x)));
C("strict stage and axioms retained",["r.warning_seen===false","r.address_space_limit_bytes===8589934592","r.elapsed_seconds<1200","r.aggregate_wall_seconds<1200",'["propext","Classical.choice","Quot.sound"]','r.environment.LEAN_NUM_THREADS==="1"'].every(x=>core.includes(x)));
C("all 35 unaccepted items excluded",E.required_absent_members.length===35&&E.required_absent_members.includes("accepted-targets.json")&&E.required_absent_members.includes("actual-target-files/P196/Actual196NongrowthAdjacency/TenTwelveElevenNineIncomingProfile.olean"));
C("descriptor still pending",desc.status==="ORIGINAL_CARRIER_BOUND_INTAKE_PENDING"&&desc.readiness===false&&desc.intake_review===null&&prep.current_intake_report===null&&!prep.descriptor_ready);
C("descriptor same full accepted payload",desc.module===t.module&&eq(desc.endpoints,t.endpoints)&&eq(desc.full_public_types,t.full_public_types)&&eq(desc.full_expanded_types,t.full_expanded_types)&&eq(desc.original_partition,E.original_partition));
C("no synthetic canonical admission",desc.trace===null&&desc.canonical_replay_key===null&&prep.trace===null&&prep.canonical_replay_key===null);
C("author invoked no data validator",["original_endpoint_requests","chunk_body_reads","intake_invocations","storage_validator_invocations","decompressor_invocations","new_native_calls","accepted_proof_reexecutions"].every(k=>prep[k]===0));
C("exact six documentary additions",I.docsCompare.files.length===6&&I.docsCompare.files.every(f=>f.status==="added"&&["AUTHOR_STATIC_CHECKS.json","DEPENDENCIES.json","PREPARATION.json","README.md","SOURCE_DELTA.json","reproduce_source_delta.js"].includes(f.filename.split("/").pop())));
C("receipt-only final child",I.finalCompare.files.length===1&&I.finalCompare.files[0].status==="added"&&I.finalCompare.files[0].filename===I.prefix+"/PUBLICATION_READBACK.json");
return {schema:"p196-root95-nine-fourteen-current-intake-control-review-v1",status:checks.every(x=>x.pass)?"CONTROL_SOURCE_PASS_INTAKE_PENDING":"CONTROL_SOURCE_BLOCKED",reviewer:"Root95",control_author:"Incoming",independent_of_control_author:true,reviewed_core:I.core,prepared_final:I.final,prefix:I.prefix,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name),roles:Object.fromEntries(Object.keys(deps.current_files).map(n=>[n,pin(files[n].content)])),source_changes:5,exact_substitutions:56,original_partition:E.original_partition,selected_object:{path:objectPath,bytes:2243912,sha256:obj.sha256},limits:{ordinary_selected:2097152,fixed_object:2243912,compressed:2097152,chunk:2097152,all_archive:67108864,expanded:268435456},operations:{intake_core:0,storage_validator:0,decompressor:0,chunk_reads:0,original_endpoint:0,native:0,ref_mutation:0},actual_intake_report:null,restoration_ready:false,P196_status:"UNDECIDED"};
}

return function(B){
 let n=0;const ok=v=>{if(!v)throw Error("Snapshot custody join "+n);n++;},C=B.catalog,I=B.inspection,M=B.manifest,L=B.layout,V=B.inventory;
 ok(C.schema==="p196.strong-snapshot-original-recovery.catalog.v1"&&I.status==="COMPLETE_ORIGINAL_TRANSPORT_INSPECTION_ONLY"&&M.status==="BUILD_PROGRESS_ONLY");
 ok(C.original.artifact_id===18310324554&&C.original.archive.bytes===694531060&&C.original.archive.sha256==="21692d02db047f66db3846d78d090acad881386edbaeacba87504ef5d160e0be");
 ok(C.current_recovery.head==="6f1983334a73831ce12fb43330c999d59295cb2c"&&C.current_recovery.run_id===52950443415&&C.current_recovery.attempt===1);
 ok(C.inner_inspection_complete===true&&C.all_outer_CRC_verified===true&&C.exact_original_ZIP_inverse===true&&C.original_zip_complete_before_mutations===true);
 ok(C.native_acceptance===false&&C.native_input_authority===null&&C.current_ownership===null&&C.payload_execution===false&&C.private_restore===false&&C.Root_snapshot_DATA===null);
 ok(I.native_acceptance===false&&I.inherited_replay_acceptance===false&&I.private_restore===false&&I.payload_execution===false&&I.native_input_authority===null&&I.current_ownership===null);
 ok(M.native_acceptance===false&&M.inherited_replay_acceptance===false&&M.accepted_unchanged_required===0&&M.fresh_replays_required===7492&&M.literal_audits_required===5);
 const eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 ok(eq(C.inspection,B.inspection_pin)&&eq(C.snapshot_manifest,B.manifest_pin));
 ok(C.member_count===17191&&I.member_count===17191&&M.entries.length===17191&&I.observed_members.length===17191);
 const rows=new Map();for(const e of I.observed_members){ok(!rows.has(e.path));rows.set(e.path,e);}
 let total=0;for(const e of M.entries){const r=rows.get(e.path);ok(!!r&&e.bytes===r.bytes&&e.sha256===r.sha256&&Number.isSafeInteger(e.bytes)&&e.bytes>=0);ok(!e.path.startsWith("/")&&!e.path.split("/").some(x=>!x||x==="."||x===".."));total+=e.bytes;}
 ok(total===2990707499&&total===I.member_bytes&&total===C.member_bytes);
 ok(C.parts.length===83&&I.parts.length===83&&V.members.length===84&&C.original.outer_members===84);
 let compressed=0;for(let j=0;j<83;j++){const p=C.parts[j],q=I.parts[j];ok(p.name==="build-progress.part-"+String(j).padStart(4,"0")+".bin"&&eq(p,q));ok(eq(C.files["snapshot/"+p.name],p));compressed+=p.bytes;}
 ok(compressed===694501285&&C.compressed.bytes===compressed&&I.compressed.bytes===compressed);
 ok(V.all_CRC_verified===true&&V.all_member_identities_verified===true&&V.archive.bytes===C.original_zip.bytes&&V.archive.sha256===C.original_zip.sha256);
 ok(L.segments.length===169&&L.all_outer_CRC_verified===true&&L.native_acceptance===false&&L.Root_snapshot_DATA===null);
 let offset=0;const coverage={};for(const s of L.segments){const f=L.files[s.path];ok(s.offset===offset&&Number.isSafeInteger(s.bytes)&&s.bytes>0&&Number.isSafeInteger(s.source_offset)&&s.source_offset>=0&&f&&s.source_offset+s.bytes<=f.bytes);offset+=s.bytes;coverage[s.path]=(coverage[s.path]||0)+s.bytes;ok(eq(f,C.files[s.path]));}
 ok(offset===694531060);for(const[p,f]of Object.entries(L.files)){ok(coverage[p]===f.bytes);}
 for(const r of V.members){ok(eq(r.identity,C.files["snapshot/"+r.path])&&r.method===0&&r.payload_end-r.payload_start===r.identity.bytes);}
 const old=B.reader_cases,cur=B.receiver_cases;ok(old.status==="PASS"&&old.run===32&&old.expected===32&&old.failed===0&&old.cases.length===32&&old.cases.every(x=>x.status==="PASS"));
 ok(cur.status==="PASS"&&cur.run===40&&cur.expected===40&&cur.failed===0&&cur.skipped===0&&cur.cases.length===40&&cur.cases.every(x=>x.status==="PASS"));
 ok(B.case_admission.total===72&&B.case_admission.native_acceptance===false&&eq(B.case_admission.old_reader,B.reader_cases_pin)&&eq(B.case_admission.current_receiver,B.receiver_cases_pin));
 ok(B.tree_check.status==="PASS_COMPLETE_PUBLISHED_DATA_TREE"&&B.tree_check.files===117&&B.tree_check.root==="00d574c64da5a96f96dbe651b633b95881e9e18d");
 return{schema:"p196.snapshot.Root-data-custody-joins.v1",status:"PASS_PUBLISHED_TRANSPORT_CUSTODY_SCOPE_ONLY",conditions:n,tree_conditions:B.tree_check.checks,members:17191,member_bytes:total,parts:83,compressed_bytes:compressed,original_zip_bytes:offset,original_archive_crc_and_full_inverse:"Verified by the exact reviewed successful receiver; this check independently joins its whole recorded outputs and published tree.",binary_payloads_reread_in_Root:false,typed_Root_DATA:null,current_owner:null,native_authority:null,native_acceptance:false,recovery_terminal_body_available:false};
};
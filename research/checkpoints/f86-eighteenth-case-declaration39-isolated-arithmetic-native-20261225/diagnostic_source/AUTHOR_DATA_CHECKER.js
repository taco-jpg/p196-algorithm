function verifyDeclarationProgressSource(F,H){
 const D=JSON.parse(F["INSTRUMENTATION_DELTA.json"]),M=JSON.parse(F["SOURCE_MANIFEST.json"]),R=JSON.parse(F["LOGGING_REQUIREMENTS.json"]),base=F[D.baseline_source_file],source=F[D.current_source_file],C=[],check=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b);
 const starts=[...base.matchAll(/^(?:private\s+)?(?:theorem|lemma|def)\s+([^\s(:]+)/gm)];
 check("49_declarations_50_markers",starts.length===49&&D.markers.length===50);if(starts.length!==49||D.markers.length!==50)throw Error("Counts");
 check("baseline_exact",H.fingerprint(base).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7"&&same(H.fingerprint(base),D.baseline_source));
 check("current_binding",same(H.fingerprint(source),D.current_source)&&M.source.sha256===D.current_source.sha256);
 let expected="",pos=0,inverse=source;
 for(let i=0;i<50;i++){const e=D.markers[i],name=starts[i]?.[1],wanted='#eval do\n  let h ← IO.FS.Handle.mk "/dev/stdout" .append\n  h.putStr "P196_CASE59_DECLARATION_PROGRESS '+(i<49?'BEGIN '+String(i+1).padStart(2,"0")+' '+name:'DECLARATIONS_COMPLETE 49')+'\\n"\n  h.flush\n\n';
 check("fixed_marker_and_boundary:"+i,e.text===wanted&&e.offset===(i<49?starts[i].index:base.indexOf("#print axioms "))&&e.offset>=pos&&inverse.split(e.text).length===2&&H.fingerprint(e.text).sha256===e.sha256);
 expected+=base.slice(pos,e.offset)+e.text;pos=e.offset;inverse=inverse.replace(e.text,"");}
 expected+=base.slice(pos);check("whole_forward_inverse",expected===source&&inverse===base);
 check("unchanged_full_audit",H.fingerprint(F["draft/FullTypeAudit.lean.txt"]).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
 check("original_17_14_five",M.original_binders===17&&M.original_premises===14&&M.conclusion_implications===5&&same(M.additional_public_premises,[]));
 check("synchronous_elaboration",base.includes("set_option Elab.async false\n"));
 check("physical_append_logging_required",R.source_handle_path==="/dev/stdout"&&R.source_handle_mode==="append"&&R.native_log_open_mode==="ab"&&R.native_log_prior_absence_required&&R.native_log_symlink_absence_required&&R.inherited_fd1_must_have_O_APPEND&&R.inherited_fd1_must_be_regular_file);
 check("uncompiled",M.compiled===false&&M.native_acceptance===null);
 return {schema:2,status:C.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"REJECTED_SOURCE_DATA",checks:C,failed:C.filter(x=>!x.pass),check_count:C.length,proof_edits:0,markers:50,native_execution:0};
}

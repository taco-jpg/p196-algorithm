function initializeFiniteTraceV8(R,I,guardTemplate,constructionSources,identityChecks){
 const name="NativeFiniteTraceLabelAgreement",module="P196.FoldedDFAMonitor.NativeEncodingCompleteness."+name,namespace="Agent104.DFASafety.NativeCNF."+name;
 const source_pin={bytes:6464,sha256:"3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1",git_blob:"e443bc047e240ea85968af52e98e242f538fa534"};
 const api_pin={bytes:7377,sha256:"f9152524305728da704a04a3d944e950dc0d9255ba98f3396928ebadd58033b5",git_blob:"334f9942d50d49a58569ca084f84516aa1194b71"};
 return {schema:"p196-finite-trace-new-v8-construction-state-v1",R,I,guard_template:guardTemplate,construction_sources:constructionSources,identity_checks:identityChecks,root:"/workspace/scratch/41adaf5a294f",module,name,namespace,prefix:"reproduction/actual196_native_finite_trace_label_agreement_41ada/hosted_first_compile",branch:"research/41ada-native-finite-trace-label-agreement-first-compile",workflow:".github/workflows/research-41ada-native-finite-trace-label-agreement-first-compile.yml",runtime:"native_finite_trace_label_agreement/first_compile",source_commit:"889c3003bc3da224aec6933136e1485c6e22f0f5",source_api_commit:"7b40c337f3a0be2262bc1d386b0423fd2bc8459f",parent:"cf5dfdfe5e9e3bc33b91c1c438d3573250739558",base_tree:"4d2d25d6160558ac7c08cca7624257e188f364aa",source_prefix:"reproduction/actual196_native_finite_trace_label_agreement_41ada/source_0001",direct:["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace","P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"],endpoints:[namespace+".checked_trace_label_agreement",namespace+".checked_labeled_cache_trace"],source_pin,api_pin,donor_commit:"860b1eed147e334a09a1ffa50c453ab3b90932f4",donor_owned_tree:"5fa95bb6b29c4af5f185ca708b67c18bd6d6772d",
 replacements:[
  ["NativeFiniteLabelAgreement","NativeFiniteTraceLabelAgreement"],
  ["native_finite_label_agreement","native_finite_trace_label_agreement"],
  ["native-finite-label-agreement","native-finite-trace-label-agreement"],
  ["native-finite-label","native-finite-trace-label"],
  ["NATIVE_FINITE_LABEL_AGREEMENT","NATIVE_FINITE_TRACE_LABEL_AGREEMENT"],
  ["checked_acceptance_label_agreement","checked_trace_label_agreement"],
  ["checked_capture_preserves_same_assignment","checked_labeled_cache_trace"],
  ["d4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832",source_pin.sha256],
  ["be723b885aad98489227e823fa35af2630032c432b3452cd12bcb5aaf8129263",api_pin.sha256],
  ["032ddde338027fcf11298b26cd98f67d0b8621d0",source_pin.git_blob],
  ["1ab274bd6b8995ce3f7776934eaee4c72f20d536","889c3003bc3da224aec6933136e1485c6e22f0f5"],
  ["39865f6fd8e917c44ef152a1ace7dc56dea51845","7b40c337f3a0be2262bc1d386b0423fd2bc8459f"],
  ["finite_label_current_accepted_dependencies","finite_trace_label_current_accepted_dependencies"],
  ["finite-label","finite-trace-label"]
 ],python_draft_pin:{bytes:48028,sha256:"281ec9852b1635cfe85e95ef9b8920aef8a947a9f537811214f0ffd973f5ce88",git_blob:"21dc849088df4f5aef18bcc5de928e8574c7979f"},guard_template_pin:{bytes:13465,sha256:"2bb72b77d0487f6c123331c5da1b2b302de5afc6978e084ad3ff47aa51cc0563",git_blob:"b53ea8d4636edb39e3abf8fdfa96e127acf6978e"},stage:"INITIALIZED_ONLY",completed_stages:[],checks:[],failure:null,invocation_history:[],source_program_evaluations:0,python_constructor_after_FULL_invocations:0,execution_authorized:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,P196:"UNRESOLVED"};
}
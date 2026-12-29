// @exec: {"yield_time_ms": 1000, "max_output_tokens": 1200}
"use strict";
/*
 * SOURCE ONLY until separately reviewed, reserved, and launched by Root.
 * Root first authenticates every source and this exact launch body using
 * immutable source-review pins. Declared digests are not a hash capability.
 * Root supervises this actual top-level exec with wait <= 1000 ms and a
 * separately armed absolute termination deadline. No internal supervisor
 * or hypothetical tool call is counted as execution.
 */
const KEY="rootOriginal196RecurrentPermutationInputAdmission0001";
const FROZEN={"program":{"bytes":9939,"sha256":"f9659d921452a44dc60d2773af980044442302ad366cbdb333e5b10649b50ada","git_blob":"0332eb2f7018b110b3b49f360bdc719e03cdb583"},"plan":{"bytes":3599,"sha256":"5fca8284690e53885012b58660c19249821a2466823411b77c2c4dff90569ec2","git_blob":"880a7dbb7a35bda83a5469daecd4be1528fdd353"},"helpers":{"hash":{"bytes":3397,"sha256":"30ad54e9d0ef632f4b36ccd1ac4f1225b951ff998bcff2ec6c0121c2e8e831d0","git_blob":"35c36f23cc7ee9bffedbfbd0263d22cd693dc44f"},"unwrap":{"bytes":202,"sha256":"d3e9c1b9137ad53447b10fd84926f7a8bf7df1b15b8fc32cae1ab4050048256a","git_blob":"06f5750f63cac2a5837ed7641e20a5e5664f099c"},"publisher":{"bytes":1879,"sha256":"e0fbdd38b3638cf0e94efa120818902dde362ae191c37bb33a93c5445d9ebd5c","git_blob":"ef005292f4a60769faf7b413c91d406ff867cca3"},"readback":{"bytes":1954,"sha256":"1b5d4fc3c66e667f872d74ab7fab8f2436fc99c547d6a4d665982eb76e46e719","git_blob":"2ef1da9636dc4b4f3628c3012836ba2f6032569a"}},"patched_readback":{"bytes":2015,"sha256":"57a69c01bd442b4eb11b899a5bd0dcec8075b39cc5a0da1fd76e022896531e63","git_blob":"5dafcca3db0952e838e31b859fdc8546c50390d8"}};
const OUTPUT_PREFIX="reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/actual_input_admission_0001";
if(load(KEY+"Entered"))throw Error("Current DATA caller is permanently closed");
store(KEY+"Entered",true);
store(KEY+"CallerEntry",{scope:KEY,closed_before_entry:true,subject_calls:0});
try {
  const prepared=load(KEY+"Prepared");
  if(!prepared || prepared.scope!==KEY ||
     prepared.status!=="ROOT_PREPARED_ONCE_RECURRENT_PERMUTATION_INPUT_ADMISSION" ||
     prepared.source_and_review_readback_pass!==true ||
     prepared.binding?.external_termination_armed!==true)
    throw Error("Genuine reviewed and armed current preparation required");
  const hashRaw=load(KEY+"HashSourceRaw");
  // This eval requires Root's independent, previously verified helper pin.
  if(typeof hashRaw!=="string")throw Error("Missing authenticated hash source");
  const H=eval(hashRaw+";({describe,utf8Bytes})");
  function same(a,b){return a && b && a.bytes===b.bytes &&
    a.sha256===b.sha256 && a.git_blob===b.git_blob;}
  function exact(raw,pin,label){
    if(typeof raw!=="string" || !same(H.describe(raw),pin))
      throw Error("Exact source identity: "+label);
    return raw;
  }
  exact(hashRaw,FROZEN.helpers.hash,"authenticated metadata hash");
  const programRaw=exact(load(KEY+"ProgramSourceRaw"),FROZEN.program,"DATA program");
  const plan=prepared.plan;
  exact(JSON.stringify(plan,null,2)+"\n",FROZEN.plan,"frozen plan");
  function metadataSources(){
    return {
      hash:exact(load("rootHashModuleCode"),FROZEN.helpers.hash,"publisher hash"),
      unwrap:exact(load("githubUnwrapCode"),FROZEN.helpers.unwrap,"provider unwrap"),
      publisher:exact(load("rootPublishTextsFn"),FROZEN.helpers.publisher,"publisher"),
      readback:exact(load("rootReadImmutablePublicationFn"),FROZEN.helpers.readback,"readback")
    };
  }
  const meta=metadataSources();
  const U=eval(meta.unwrap+";U");
  const P=eval(meta.publisher+";publishTexts");
  const patched=meta.readback.replace("if(cm.sha!==o.commit",
    "if(cm.parents.length!==1)throw Error('Sole parent required');if(cm.sha!==o.commit");
  exact(patched,FROZEN.patched_readback,"sole-parent readback");
  const R=eval(patched+";readImmutablePublication");
  const factory=eval(programRaw+";makeOriginal196RecurrentPermutationInputAdmission");
  const HEX40=/^[0-9a-f]{40}$/;
  if(!HEX40.test(prepared.output_parent) || !HEX40.test(prepared.output_parent_tree) ||
     prepared.output_parent!==prepared.binding.preentry_commit ||
     prepared.output_prefix!==OUTPUT_PREFIX)
    throw Error("Exact new DATA output publication boundary");
  let parent=prepared.output_parent,tree=prepared.output_parent_tree;
  const calls={data_reads:0,publication_phases:0,metadata_body_reads:0};
  function saveCalls(){store(KEY+"CallerCounters",{...calls,subject_calls:0,
    original_reads:0,archive_reads:0,trial_calls:0,old_scope_entries:0});}
  const caps={
    describeText:H.describe,
    now:()=>Date.now(),
    saveRetained:(key,value)=>{store(KEY+":"+key,value);return true;},
    readWhole:async wanted=>{
      const expected=plan.immutable_inputs[calls.data_reads];
      if(calls.data_reads>=4 || wanted.ordinal!==calls.data_reads+1 ||
         !expected || expected.path!==wanted.path || !same(wanted,expected) ||
         plan.repository_full_name!=="taco-jpg/p196-algorithm")
        throw Error("Current exact four-input read allowance");
      const index=calls.data_reads++;
      saveCalls();store(KEY+"DataReadIntent:"+index,wanted);
      const tool=await tools.mcp__codex_apps__github_fetch_blob({
        repository_full_name:plan.repository_full_name,blob_sha:wanted.git_blob});
      store(KEY+"DataReadEnvelope:"+index,tool);
      if(tool.isError)throw Error("Saved-part read failed closed");
      const body=tool.structuredContent??U(tool);
      if(!body || typeof body.content!=="string")
        throw Error("Complete saved-part text required");
      return {raw:body.content,raw_tool_envelope:tool,requested_locator:wanted};
    },
    publishReadback:async (phase,files,aliases)=>{
      const phases=["whole_input_custody","parsed_input_admission"];
      if(calls.publication_phases>=2 || phase!==phases[calls.publication_phases])
        throw Error("Exact one-shot DATA publication phase");
      calls.publication_phases++;saveCalls();
      const key=KEY+"Publication:"+phase;
      const textRows=Object.entries(files).map(([path,raw])=>{
        if(typeof raw!=="string")throw Error("Exact publication text");
        return {path,mode:"100644",...H.describe(raw)};
      });
      const rows=[...textRows,...aliases.map(x=>({path:x.path,mode:"100644",bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}))];
      store(key+"CallerIntent",{parent,tree,phase,rows,no_ref:true,retry:false});
      metadataSources();
      const pub=await P({key,parent,base_tree:tree,prefix:OUTPUT_PREFIX+"/"+phase,
        message:"Preserve exact recurrent-permutation input "+phase+"; no trial entry",
        texts:files,additional:aliases});
      store(key+"CallerPublication",pub);
      metadataSources();
      const rb=await R({key:key+"Readback",commit:pub.commit,tree:pub.tree,
        parent,prefix:OUTPUT_PREFIX+"/"+phase,rows});
      store(key+"CallerPathReadback",rb);
      const rawChecks=[];
      for(const row of textRows){
        if(calls.metadata_body_reads>=2)
          throw Error("Exact two metadata-body readback cap");
        const ordinal=calls.metadata_body_reads++;
        saveCalls();store(key+"RawReadIntent:"+ordinal,row);
        const tool=await tools.mcp__codex_apps__github_fetch_blob({
          repository_full_name:"taco-jpg/p196-algorithm",blob_sha:row.git_blob});
        store(key+"RawReadEnvelope:"+ordinal,tool);
        if(tool.isError)throw Error("Output-body readback failed closed");
        const body=tool.structuredContent??U(tool);
        if(!body || body.content!==files[row.path] ||
           !same(H.describe(body.content),row))
          throw Error("Exact complete output raw readback: "+row.path);
        rawChecks.push({path:row.path,...H.describe(body.content),pass:true});
      }
      store(key+"CallerRawReadback",rawChecks);
      parent=pub.commit;tree=pub.tree;
      return {status:"PASS_EXACT_IMMUTABLE_READBACK",commit:pub.commit,
        tree:pub.tree,owned_tree:rb.owned_tree,prefix:OUTPUT_PREFIX+"/"+phase,
        records:rows.map(({path,bytes,sha256,git_blob})=>({path,bytes,sha256,git_blob}))};
    }
  };
  const recovery=factory(caps,plan);
  store(KEY+"FactoryReceipt",{factory_calls:1,run_calls_before_entry:0,
    program:FROZEN.program,plan:FROZEN.plan,
    semantic_acceptance:false});
  store(KEY+"RunClosedBeforeEntry",true);
  const result=await recovery.runOnce(prepared.binding);
  store(KEY+"FinalReturnedReceipt",result);
  store(KEY+"CallerComplete",{...calls,status:result.status,scope_closed:true});
  text({scope:KEY,status:result.status,counts:result.counts,
    admission_publication:{commit:result.finalPublication.commit,
      tree:result.finalPublication.tree,prefix:result.finalPublication.prefix},
    semantic_acceptance:false,trial_calls:0});
} catch(error) {
  store(KEY+"CallerFailure",{scope:KEY,scope_closed:true,
    name:String(error?.name??"Error"),message:String(error?.message??error).slice(0,1200),
    retained_values_are_not_cleared:true,automatic_retry:false,
    semantic_acceptance:false});
  throw error;
}

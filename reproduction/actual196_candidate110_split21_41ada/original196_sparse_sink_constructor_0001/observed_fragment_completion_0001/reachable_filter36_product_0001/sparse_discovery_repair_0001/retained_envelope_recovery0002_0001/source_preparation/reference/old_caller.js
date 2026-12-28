async function rootRecoverExactSavedInputs0001() {
  const scope="rootOriginal196SavedInputRecovery0001", key="rootSparseRecovery0001";
  const H=eval(load("rootHashModuleCode")+";({describe})");
  const eq=eval("("+load("rootTypedEqualFn")+")");
  const P=eval("("+load("rootPublishTextsFn")+")");
  const R=eval("("+load("rootReadImmutablePublicationFn")+")");
  const exactText=eval("("+load("rootGithubOriginalTextCode")+")");
  const binding=load(scope+"Binding"), preentry=load(scope+"PreentryPublicationResult");
  const current=load(key+"RootSourcePublicationResult");
  const planRaw=load(key+"PlanRaw"), plan=load(key+"Plan");
  const sourceRaw=load(key+"RecoverySourceRaw"), verifierRaw=load(key+"StreamingSourceRaw");
  const sourcePin=load(key+"Handoff").critical.source;
  const canonical=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const need=(ok,msg)=>{if(!ok)throw Error(msg);};
  need(binding && current && preentry && load(scope+"PreentryReadbackResult")?.status==="PASS","Current source and durable preentry custody");
  need(load(key+"RootSourceReadbackResult")?.status==="PASS","Root source adoption readback");
  need(binding.Root_source_adoption_commit===current.commit && binding.claim_commit===preentry.commit &&
       binding.claim_readback_pass===true && binding.authorized===true,"Exact current reservation");
  need(eq(H.describe(planRaw),binding.plan_pin) && eq(plan,JSON.parse(planRaw)),"Small metadata plan authentication");
  need(eq(H.describe(sourceRaw),canonical(sourcePin)) &&
       eq(H.describe(verifierRaw),binding.verifier_source),"Exact reviewed boundary and streaming source");
  need(load(scope+"DriverAttempted")!==true && load(scope+"RecoveryAttempted")!==true,"Fresh one-shot recovery");
  need(load(scope+"Reserved")===true && load(scope+"SourceAndCallbacksAdopted")===true,"Explicit distinct allowance");
  store(scope+"DriverAttempted",true);
  store(scope+"RecoveryAttempted",true);
  store(scope+"ClosedBeforeEvaluation",true);
  const expected=[];
  for(const [input,d] of [["original_result",plan.result],["physical",plan.physical]])
    for(const part of d.parts)expected.push({
      repository:plan.repository,input,
      publication_commit:input==="original_result"?plan.result_publication_commit:null,
      publication_path:input==="original_result"?plan.result_publication_prefix+"/"+part.path:null,
      git_blob:part.git_blob,bytes:part.bytes,sha256:part.sha256
    });
  let reads=0, progressCalls=0, publicationCalls=0;
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function exactASCIIBase64(raw,bytes) {
    need(typeof raw==="string" && raw.length===bytes && bytes<=262144,"Bounded exact text bytes");
    const chunks=[];let part="";
    for(let i=0;i<raw.length;i+=3){
      const a=raw.charCodeAt(i),hasB=i+1<raw.length,hasC=i+2<raw.length;
      const b=hasB?raw.charCodeAt(i+1):0,c=hasC?raw.charCodeAt(i+2):0;
      need(a<128&&b<128&&c<128,"ASCII-only connector transport");
      const v=(a<<16)|(b<<8)|c;
      part+=alphabet[(v>>>18)&63]+alphabet[(v>>>12)&63]+(hasB?alphabet[(v>>>6)&63]:"=")+(hasC?alphabet[v&63]:"=");
      if(part.length>=8192){chunks.push(part);part="";}
    }
    if(part)chunks.push(part);
    return chunks.join("");
  }
  async function readSavedPart(locator) {
    need(reads<150 && eq(locator,expected[reads]),"Exact next immutable saved-body locator");
    const n=++reads, partKey=scope+"Part:"+n;
    need(load(partKey+"ReadAttempted")!==true,"Saved part allowance is closed");
    store(partKey+"ReadAttempted",true);
    store(partKey+"Locator",locator);
    const tool=await tools.mcp__codex_apps__github_fetch_blob({
      repository_full_name:"taco-jpg/p196-algorithm",blob_sha:locator.git_blob
    });
    store(partKey+"RawToolEnvelope",tool);
    const raw=exactText(tool);
    const data=exactASCIIBase64(raw,locator.bytes);
    store(partKey+"Transport",{status:"EXACT_TEXT_ENVELOPE_PRESERVED_ASCII_BASE64_ENCODING_ONLY",bytes:locator.bytes,hash_acceptance:false});
    return {encoding:"base64",data};
  }
  async function saveProgress(progress) {
    need(progress.scope===scope && progress.saved_body_reads===reads &&
         progress.saved_body_reads===progressCalls+1 && progress.mathematical_calls===0,"Exact ordered streaming progress");
    const n=++progressCalls;
    store(scope+"Part:"+n+"Progress",progress);
    store(scope+"LastProgress",progress);
    store(scope+"Counts",{saved_body_reads:reads,progress_calls:progressCalls,
      recovery_parse_count:progress.recovery_parse_count,trial_calls:0});
    if(n%25===0||n===150)notify({scope,verified_saved_parts:n,total:150,trial_calls:0});
    return true;
  }
  async function publishWholeByteReceipt(record) {
    need(publicationCalls===0 && reads===150 && progressCalls===150,"Whole-byte publication allowance");
    publicationCalls++;
    need(record.scope===scope && record.Root_reservation_commit===binding.Root_reservation_commit &&
         record.claim_commit===preentry.commit && record.recovery_parse_count.original_result===0 &&
         record.recovery_parse_count.physical===0 && record.mathematical_calls===0,"Bytes-before-parse record");
    store(scope+"WholeByteReceipt",record);
    const options={key:scope+"WholeBytePublication",parent:preentry.commit,base_tree:preentry.tree,
      prefix:load(scope+"PreentryPublicationOptions").prefix+"/whole_byte_custody",
      texts:{"whole_byte_receipt.json":JSON.stringify(record,null,2)+"\n"},
      message:"P196: preserve exact saved-input recovery bytes before either subject parse"};
    store(options.key+"Options",options);
    const pub=await P(options);
    await R({key:scope+"WholeByteReadback",commit:pub.commit,tree:pub.tree,parent:options.parent,
      prefix:options.prefix,rows:pub.rows});
    const row=pub.rows[0];
    need(eq(H.describe(options.texts["whole_byte_receipt.json"]),canonical(row)),"Exact supplied byte receipt pin");
    const result={commit:pub.commit,record_git_blob:row.git_blob,record_sha256:row.sha256,
      record_bytes:row.bytes,readback_pass:true};
    store(scope+"WholeByteCustody",result);
    return result;
  }
  store(scope+"StreamingFactoryAttempted",true);
  const verifier=eval(verifierRaw+";makeRescueOrderedBinaryWholeFileVerifier")();
  store(scope+"RecoveryFactoryAttempted",true);
  const recovery=eval(sourceRaw+";makeOriginal196ExactSavedInputRecovery")({
    verifier,readSavedPart,saveProgress,publishWholeByteReceipt
  });
  store(scope+"RecoverOnceAttempted",true);
  const outcome=await recovery.recoverOnce(binding,plan);
  store(scope+"Recovered",outcome);
  store(scope+"ExecutionCompleted",true);
  store(scope+"CallbackCounts",{reads,progressCalls,publicationCalls});
  if(outcome.status!=="PASS_EXACT_RECOVERED_OBJECTS_NO_MATHEMATICAL_ACCEPTANCE"){
    store(scope+"Rejection",outcome);
    return {status:outcome.status,phase:outcome.phase,failure:outcome.failure,
      saved_body_reads:outcome.saved_body_reads,recovery_parse_count:outcome.recovery_parse_count,scope_closed:true};
  }
  const previous=load(scope+"WholeBytePublicationResult");
  const options={key:scope+"ParseReceipt",parent:previous.commit,base_tree:previous.tree,
    prefix:load(scope+"PreentryPublicationOptions").prefix+"/parse_receipt",
    texts:{"parse_receipt.json":JSON.stringify(outcome.receipt,null,2)+"\n"},
    message:"P196: publish distinct one-shot saved-input recovery parse receipt"};
  store(options.key+"Options",options);
  const pub=await P(options);
  await R({key:scope+"ParseReceiptReadback",commit:pub.commit,tree:pub.tree,parent:options.parent,
    prefix:options.prefix,rows:pub.rows});
  const row=pub.rows[0], receiptPublication={commit:pub.commit,record_git_blob:row.git_blob,
    record_sha256:row.sha256,record_bytes:row.bytes,readback_pass:true};
  store(scope+"ParseReceiptPublication",receiptPublication);
  store(scope+"Complete",true);
  return {status:outcome.status,scope_closed:true,saved_body_reads:reads,
    historical_parse_counts:{original_result:1,physical:1},recovery_parse_count:outcome.receipt.recovery_parse_count,
    parse_receipt:receiptPublication,trial_calls:0,P196:"UNRESOLVED"};
}

async function rootRecoverRetainedSavedInputs0002() {
  const scope="rootOriginal196SavedInputRecovery0002", key="rootSparseRecovery0002";
  const previousScope="rootOriginal196SavedInputRecovery0001";
  const H=eval(load("rootHashModuleCode")+";({describe})");
  const eq=eval("("+load("rootTypedEqualFn")+")");
  const P=eval("("+load("rootPublishTextsFn")+")");
  const R=eval("("+load("rootReadImmutablePublicationFn")+")");
  const exactText=eval("("+load("rootGithubOriginalTextCode")+")");
  const binding=load(scope+"Binding"), preentry=load(scope+"PreentryPublicationResult");
  const current=load(key+"RootSourcePublicationResult");
  const planRaw=load(key+"PlanRaw"), plan=load(key+"Plan");
  const sourceRaw=load(key+"RecoverySourceRaw"), verifierRaw=load(key+"StreamingSourceRaw");
  const critical=load(key+"Handoff").critical, sourcePin=critical.source;
  const priorReceiptRaw=load(key+"PriorWholeByteReceiptRaw");
  const priorDispositionRaw=load(key+"PriorFailureDispositionRaw");
  const canonical=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const need=(ok,msg)=>{if(!ok)throw Error(msg);};
  need(binding && current && preentry && load(scope+"PreentryReadbackResult")?.status==="PASS","Current source and durable preentry custody");
  need(load(key+"RootSourceReadbackResult")?.status==="PASS","Root source adoption readback");
  need(binding.Root_source_adoption_commit===current.commit && binding.claim_commit===preentry.commit &&
       binding.claim_readback_pass===true && binding.authorized===true,"Exact current reservation");
  need(eq(H.describe(planRaw),binding.plan_pin) && eq(plan,JSON.parse(planRaw)),"Small metadata plan authentication");
  need(eq(H.describe(sourceRaw),canonical(sourcePin)) &&
       eq(H.describe(verifierRaw),binding.verifier_source) &&
       eq(H.describe(load(key+"CallerSourceRaw")),canonical(critical.caller)),
       "Exact reviewed boundary, caller and unchanged streaming source");
  need(eq(H.describe(priorReceiptRaw),binding.prior_whole_byte_receipt_pin) &&
       eq(H.describe(priorDispositionRaw),binding.prior_failure_disposition_pin),
       "Authentic small prior receipt and closed-failure metadata");
  const prior={whole_byte_receipt:JSON.parse(priorReceiptRaw),
    closed_failure_disposition:JSON.parse(priorDispositionRaw)};
  const oldOutcome=load(previousScope+"Recovered"), oldCounts=load(previousScope+"CallbackCounts");
  need(oldOutcome?.status==="REJECTED_RECOVERY_CLOSED" && oldOutcome.scope_closed===true &&
       oldOutcome.phase==="WHOLE_BYTE_CUSTODY" && oldOutcome.saved_body_reads===150 &&
       oldOutcome.recovery_parse_count.original_result===0 &&
       oldOutcome.recovery_parse_count.physical===0 &&
       oldCounts?.reads===150 && oldCounts.progressCalls===150 && oldCounts.publicationCalls===1 &&
       eq(load(previousScope+"WholeByteReceipt"),prior.whole_byte_receipt),
       "Retained old scope is rejected and closed with 150 reads and zero parses");
  need(load("rootOriginal196ReachableFilter36SparseRepairV8Trial0002Attempted")===undefined,
       "Sparse trial0002 remains unentered");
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
  let reads=0, progressCalls=0, publicationCalls=0, retainedTextCalls=0, parseGuardCalls=0;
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
  async function readRetainedPart(locator) {
    need(reads<150 && eq(locator,expected[reads]),"Exact next retained-envelope locator");
    const n=++reads, partKey=scope+"Part:"+n, previousKey=previousScope+"Part:"+n;
    need(load(partKey+"RetainedAccessAttempted")!==true,"Retained part allowance is closed");
    store(partKey+"RetainedAccessAttempted",true);
    store(partKey+"Locator",locator);
    const previousProgress=load(previousKey+"Progress");
    need(load(previousKey+"ReadAttempted")===true && eq(load(previousKey+"Locator"),locator) &&
         previousProgress?.scope===previousScope && previousProgress.saved_body_reads===n &&
         previousProgress.phase==="EXACT_PART_AND_STREAM_VERIFIED" &&
         previousProgress.recovery_parse_count.original_result===0 &&
         previousProgress.recovery_parse_count.physical===0 &&
         previousProgress.mathematical_calls===0,"Exact previously verified retained envelope");
    const tool=load(previousKey+"RawToolEnvelope");
    need(tool!==undefined && tool!==null,"Retained envelope is missing; no acquisition fallback");
    store(partKey+"RetainedEnvelopeReference",{previous_scope:previousScope,
      previous_store:previousKey+"RawToolEnvelope",new_external_subject_reads:0});
    const raw=exactText(tool);
    const data=exactASCIIBase64(raw,locator.bytes);
    store(partKey+"Transport",{status:"RETAINED_EXACT_TEXT_ENVELOPE_ASCII_BASE64_ENCODING_ONLY",
      bytes:locator.bytes,new_external_subject_reads:0,current_hash_acceptance:false});
    return {encoding:"base64",data};
  }
  async function saveProgress(progress) {
    need(progress.scope===scope && progress.retained_envelope_reads===reads &&
         progress.retained_envelope_reads===progressCalls+1 &&
         progress.saved_body_reads===0 && progress.new_external_subject_reads===0 &&
         progress.mathematical_calls===0,"Exact ordered current streaming progress");
    const n=++progressCalls, previous=load(previousScope+"Part:"+n+"Progress");
    need(eq(progress.state,previous.state) && eq(progress.receipt,previous.receipt),
         "Current byte verification agrees with exact retained prior part state");
    store(scope+"Part:"+n+"Progress",progress);
    store(scope+"LastProgress",progress);
    store(scope+"Counts",{saved_body_reads:0,new_external_subject_reads:0,
      retained_envelope_reads:reads,progress_calls:progressCalls,
      recovery_parse_count:progress.recovery_parse_count,trial_calls:0});
    if(n%25===0||n===150)notify({scope,verified_retained_parts:n,total:150,
      new_external_subject_reads:0,trial_calls:0});
    return true;
  }
  function saveRetainedText(input,raw,receipt) {
    const expectedInput=retainedTextCalls===0?"original_result":"physical";
    need(retainedTextCalls<2 && input===expectedInput &&
         reads===(input==="original_result"?149:150) && progressCalls===reads,
         "Ordered completed text preservation");
    const textKey=scope+"RetainedText:"+input;
    need(load(textKey+"SaveAttempted")!==true && typeof raw==="string" &&
         raw.length===prior.whole_byte_receipt[input].bytes &&
         eq(receipt,prior.whole_byte_receipt[input]),"Current whole identity before retained text save");
    store(textKey+"SaveAttempted",true);
    retainedTextCalls++;
    store(textKey,raw);
    store(textKey+"Receipt",receipt);
    need(load(textKey)===raw && eq(load(textKey+"Receipt"),receipt),
         "Root-owned exact text and receipt must survive the memory save");
    store(textKey+"Saved",true);
    return true;
  }
  function saveParseGuard(input,wholePublication) {
    need(parseGuardCalls<2 && input===(parseGuardCalls===0?"original_result":"physical"),
         "Ordered one-shot parse allowance");
    need(load(scope+"WholeByteReadbackResult")?.status==="PASS" &&
         eq(load(scope+"WholeByteCustody"),wholePublication) &&
         load(scope+"RetainedText:original_resultSaved")===true &&
         load(scope+"RetainedText:physicalSaved")===true,"Current readback and retained texts before parse");
    const guard=scope+"ParseGuard:"+input;
    need(load(guard+"Closed")!==true,"This input parse guard is permanently closed");
    store(guard+"Closed",true);
    parseGuardCalls++;
    store(guard,{status:"CLAIMED_IMMEDIATELY_BEFORE_SINGLE_JSON_PARSE",
      input,whole_byte_custody:wholePublication,actual_parse_outcome:"PENDING",
      automatic_retry:false,previous_recovery_reentry:false});
    return true;
  }
  async function publishWholeByteReceipt(record) {
    need(publicationCalls===0 && reads===150 && progressCalls===150 && retainedTextCalls===2 &&
         load(scope+"RetainedText:original_resultSaved")===true &&
         load(scope+"RetainedText:physicalSaved")===true,"Whole-byte publication after retained-text custody");
    publicationCalls++;
    need(record.scope===scope && record.Root_reservation_commit===binding.Root_reservation_commit &&
         record.claim_commit===preentry.commit && record.recovery_parse_count.original_result===0 &&
         record.recovery_parse_count.physical===0 && record.mathematical_calls===0 &&
         record.saved_body_reads===0 && record.retained_envelope_reads===150 &&
         record.new_external_subject_reads===0 &&
         record.previous_recovery.scope===previousScope &&
         record.previous_recovery.saved_body_reads===150 &&
         record.previous_recovery.recovery_parse_count.original_result===0 &&
         record.previous_recovery.recovery_parse_count.physical===0,
         "Current bytes before parse with old closed counters preserved");
    store(scope+"WholeByteReceipt",record);
    const options={key:scope+"WholeBytePublication",parent:preentry.commit,base_tree:preentry.tree,
      prefix:load(scope+"PreentryPublicationOptions").prefix+"/whole_byte_custody",
      texts:{"whole_byte_receipt.json":JSON.stringify(record,null,2)+"\n"},
      message:"P196: preserve retained-envelope recovery0002 bytes before either subject parse"};
    store(options.key+"Options",options);
    const pub=await P(options);
    const readback=await R({key:scope+"WholeByteReadback",commit:pub.commit,tree:pub.tree,parent:options.parent,
      prefix:options.prefix,rows:pub.rows});
    need(readback?.status==="PASS","Explicit current whole-byte readback PASS");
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
  const recovery=eval(sourceRaw+";makeOriginal196RetainedEnvelopeRecovery")({
    verifier,readRetainedPart,saveProgress,saveRetainedText,saveParseGuard,publishWholeByteReceipt
  });
  store(scope+"RecoverRetainedOnceAttempted",true);
  const outcome=await recovery.recoverRetainedOnce(binding,plan,prior);
  store(scope+"Recovered",outcome);
  store(scope+"ExecutionCompleted",true);
  store(scope+"CallbackCounts",{retainedEnvelopeReads:reads,progressCalls,publicationCalls,
    retainedTextCalls,parseGuardCalls,newExternalSubjectReads:0});
  store(scope+"ParseOutcome",{status:outcome.status,counts:outcome.receipt?.recovery_parse_count ||
    outcome.recovery_parse_count,scope_closed:true});
  if(outcome.status!=="PASS_EXACT_RECOVERED_OBJECTS_NO_MATHEMATICAL_ACCEPTANCE"){
    store(scope+"Rejection",outcome);
    return {status:outcome.status,phase:outcome.phase,failure:outcome.failure,
      saved_body_reads:0,new_external_subject_reads:0,retained_envelope_reads:reads,
      recovery_parse_count:outcome.recovery_parse_count,
      retained_texts_saved:outcome.retained_texts_saved,scope_closed:true};
  }
  const previous=load(scope+"WholeBytePublicationResult");
  const options={key:scope+"ParseReceipt",parent:previous.commit,base_tree:previous.tree,
    prefix:load(scope+"PreentryPublicationOptions").prefix+"/parse_receipt",
    texts:{"parse_receipt.json":JSON.stringify(outcome.receipt,null,2)+"\n"},
    message:"P196: publish distinct retained-envelope recovery0002 parse receipt"};
  need(load(scope+"ParseReceiptAttempted")!==true,"Parse-receipt publication allowance is closed");
  store(scope+"ParseReceiptAttempted",true);
  store(options.key+"Options",options);
  try {
    const pub=await P(options);
    const readback=await R({key:scope+"ParseReceiptReadback",commit:pub.commit,tree:pub.tree,parent:options.parent,
      prefix:options.prefix,rows:pub.rows});
    need(readback?.status==="PASS","Explicit current parse-receipt readback PASS");
    const row=pub.rows[0], receiptPublication={commit:pub.commit,record_git_blob:row.git_blob,
      record_sha256:row.sha256,record_bytes:row.bytes,readback_pass:true};
    need(eq(H.describe(options.texts["parse_receipt.json"]),canonical(row)),"Exact parse receipt bytes");
    store(scope+"ParseReceiptPublication",receiptPublication);
    store(scope+"Complete",true);
    return {status:outcome.status,scope_closed:true,saved_body_reads:0,
      new_external_subject_reads:0,retained_envelope_reads:reads,
      previous_recovery_parse_counts:{original_result:0,physical:0},
      historical_parse_counts:{original_result:1,physical:1},
      recovery_parse_count:outcome.receipt.recovery_parse_count,
      retained_texts_saved:{original_result:true,physical:true},
      parse_receipt:receiptPublication,trial_calls:0,P196:"UNRESOLVED"};
  } catch(error) {
    const failure={status:"REJECTED_PARSE_RECEIPT_CUSTODY_SCOPE_CLOSED",scope_closed:true,
      phase:"PARSE_RECEIPT_PUBLICATION_OR_READBACK",
      name:String(error?.name||"Error").slice(0,128),
      message:String(error?.message||error).slice(0,2048),
      recovery_parse_count:outcome.receipt.recovery_parse_count,
      saved_body_reads:0,new_external_subject_reads:0,retained_envelope_reads:reads,
      parsed_objects_preserved:true,retained_texts_saved:{original_result:true,physical:true},
      automatic_retry:false,trial_calls:0};
    store(scope+"PostParseCustodyFailure",failure);
    return failure;
  }
}
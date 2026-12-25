function executeQuery13CoverageOnce(hashUtf8) {
  const key="history159_query13_coverage_extraction01";
  const g=load(key),cp=load("p196_query13_coverage_consumed_checkpoint_readback");
  const intent=g?.durable_intent;
  if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.invocations!==0||
      g.body_started!==false||g.execution_authorized!==true||
      g.plan_sha256!=="8875cb808453928e200a144ab3aed0d793c2ada9219d69b3b46c529fd691ce1e"||
      g.generator_sha256!=="47a44de9f434f6b144ba50bf4ff70c0cd4b60b61cdee03b47cce1ef3dc288116"||
      g.template_sha256!=="76cc1f2ffae0e632605aa25851ddfd3791a001647dd3506aa263e534ea870be6"||
      !intent||!/^[0-9a-f]{40}$/.test(intent.blob)||
      !/^[0-9a-f]{64}$/.test(intent.sha256)||
      !Number.isSafeInteger(intent.bytes)||intent.bytes<=0||
      !cp||cp.exact!==true||cp.intent_blob!==intent.blob||
      cp.intent_sha256!==intent.sha256||!/^[0-9a-f]{40}$/.test(cp.commit))
    throw new Error("Exact root-authorized durable consumed coverage intent required");
  store(key,{...g,status:"RUNNING",invocations:1,body_started:true});
  try {
    const generatorText=load("p196_query13_coverage_generator02_text");
    const templateText=load("p196_query13_coverage_template02_text");
    const eh=hashUtf8(generatorText),th=hashUtf8(templateText);
    if(eh.sha256!=="47a44de9f434f6b144ba50bf4ff70c0cd4b60b61cdee03b47cce1ef3dc288116"||eh.bytes!==12370||
       th.sha256!=="76cc1f2ffae0e632605aa25851ddfd3791a001647dd3506aa263e534ea870be6"||th.bytes!==56751)
      throw new Error("Exact frozen coverage generator and template required");
    const names=["p196_zero_filter_base_input_text","p196_zero_filter_six_input_text","p196_binary04_actual_result_text","p196_zero_actual_result_text","p196_eighth_actual_result_text","p196_ninth_actual_result_text","p196_tenth_actual_result_text","p196_linked_six_actual_result_text","p196_two_eight_actual_result_text","p196_ten_row_gap_actual_result_text"];
    const rawInputs=names.map(name=>load(name));
    const generate=eval("("+generatorText+")");
    const result=generate(rawInputs,templateText,hashUtf8);
    store("p196_query13_coverage_first_result",result);
    const raw=JSON.stringify(result);
    store("p196_query13_coverage_first_result_text",raw);
    const identity=hashUtf8(raw);
    store("p196_query13_coverage_first_result_identity",identity);
    if(identity.bytes>8388608)throw new Error("Fixed coverage result byte bound");
    store(key,{...g,status:"RETURNED",invocations:1,body_started:true,result_identity:identity});
    return identity;
  } catch(error) {
    const failure={name:String(error?.name||"Error"),message:String(error?.message||error)};
    store("p196_query13_coverage_first_exception",failure);
    store(key,{...g,status:"THREW",invocations:1,body_started:true,first_exception:failure});
    throw error;
  }
}

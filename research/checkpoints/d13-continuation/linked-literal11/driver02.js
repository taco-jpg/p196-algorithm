function executeLinkedSixLiteralOnce(hashUtf8) {
  const key="history159_linked_six_literal_extraction01";
  const g=load(key),cp=load("p196_linked_literal_consumed_checkpoint_readback");
  if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.invocations!==0||g.body_started!==false||
      g.prepared_plan_sha256!=="064704a3a6c430a334fb0b81a53ffa1655b60c263454cb6ed9e6f8e45da74073"||
      !cp||cp.exact!==true)
    throw new Error("Exact durable consumed extraction intent required");
  store(key,{...g,status:"RUNNING",invocations:1,body_started:true});
  try {
    const text=load("p196_linked_literal_extractor01_text");
    const template=load("p196_linked_literal_template01_text");
    const eh=hashUtf8(text),th=hashUtf8(template);
    if(eh.sha256!=="8170afcfac29b37eacc6b80582004f90901457a70a639ea94dcdb9e352aeb4a6"||eh.bytes!==14119||
       th.sha256!=="8b5e8a103de832e17dc917f4713f3882ca12c7adba09d9d8b1e9a7abd4678fe8"||th.bytes!==10792)
      throw new Error("Exact frozen extractor/template required");
    const names=["p196_zero_filter_base_input_text","p196_zero_filter_six_input_text",
      "p196_binary04_actual_result_text","p196_zero_actual_result_text",
      "p196_eighth_actual_result_text","p196_ninth_actual_result_text",
      "p196_tenth_actual_result_text","p196_linked_six_actual_result_text"];
    const raws=names.map(name=>load(name));
    const extract=eval("("+text+")");
    const result=extract(raws,template,hashUtf8);
    store("p196_linked_literal_first_result",result);
    const resultText=JSON.stringify(result,null,2)+"\n";
    store("p196_linked_literal_first_result_text",resultText);
    const identity=hashUtf8(resultText);
    store("p196_linked_literal_first_result_identity",identity);
    store(key,{...g,status:"RETURNED",invocations:1,body_started:true,result:identity});
    return identity;
  } catch(error) {
    const failure={name:String(error?.name||"Error"),message:String(error?.message||error)};
    store("p196_linked_literal_first_exception",failure);
    store(key,{...g,status:"THREW",invocations:1,body_started:true,first_exception:failure});
    throw error;
  }
}

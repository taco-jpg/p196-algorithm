function executeTwoEightWordsLiteralOnce(hashUtf8) {
  const key="history159_two_eight_words_literal_extraction01";
  const g=load(key),cp=load("p196_two_eight_literal_consumed_checkpoint_readback");
  if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.invocations!==0||g.body_started!==false||
      g.prepared_plan_sha256!=="d4b4ba08814638ba987da60b29d80c807692d795ecd6aa938ca65692032d9df8"||!cp||cp.exact!==true)
    throw new Error("Exact durable consumed extraction intent required");
  store(key,{...g,status:"RUNNING",invocations:1,body_started:true});
  try {
    const text=load("p196_two_eight_literal_extractor01_text");
    const template=load("p196_two_eight_literal_template01_text");
    const eh=hashUtf8(text),th=hashUtf8(template);
    if(eh.sha256!=="f8ec616db29619c03535ae774c794e1bd9b0a7d68c6bafd5e3a919a112370ae3"||eh.bytes!==16997||
       th.sha256!=="5bb3dcbf84abb142010e20cfd8196ee7bafcbda2c1380b8e598c456eaa23ed7b"||th.bytes!==19573)
      throw new Error("Exact frozen extractor/template required");
    const pinText=load("p196_two_eight_literal_actual_result_binding_text"),ph=hashUtf8(pinText);
    if(!g.actual_result_binding||ph.sha256!==g.actual_result_binding.sha256||
       ph.bytes!==g.actual_result_binding.bytes)
      throw new Error("Exact actual-result binding required");
    const pin=JSON.parse(pinText),qg=load("history159_two_eight_words_execution01");
    if(!qg||qg.status!=="RETURNED"||qg.invocations!==1||
       qg.result_identity?.sha256!==pin.sha256||qg.result_identity?.bytes!==pin.bytes)
      throw new Error("Original query guard must remain RETURNED1");
    const names=["p196_zero_filter_base_input_text","p196_zero_filter_six_input_text",
      "p196_binary04_actual_result_text","p196_zero_actual_result_text",
      "p196_eighth_actual_result_text","p196_ninth_actual_result_text",
      "p196_tenth_actual_result_text","p196_linked_six_actual_result_text"];
    const raws=names.map(name=>load(name));
    const extract=eval("("+text+")");
    const result=extract(raws,load("p196_two_eight_actual_result_text"),pin,template,hashUtf8);
    store("p196_two_eight_literal_first_result",result);
    const raw=JSON.stringify(result,null,2)+"\n";
    store("p196_two_eight_literal_first_result_text",raw);
    const identity=hashUtf8(raw);
    store("p196_two_eight_literal_first_result_identity",identity);
    store(key,{...g,status:"RETURNED",invocations:1,body_started:true,result:identity});
    return identity;
  } catch(error) {
    const failure={name:String(error?.name||"Error"),message:String(error?.message||error)};
    store("p196_two_eight_literal_first_exception",failure);
    store(key,{...g,status:"THREW",invocations:1,body_started:true,first_exception:failure});
    throw error;
  }
}

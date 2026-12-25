function executeTenRowGapLiteralOnce(hashUtf8) {
  const key="history159_ten_row_gap_literal_extraction01";
  const g=load(key),cp=load("p196_ten_row_gap_literal_consumed_checkpoint_readback");
  if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.invocations!==0||g.body_started!==false||
      g.prepared_plan_sha256!=="1b16144f6bd7865d99e8c015daf0b7721c234f7c03aa677238efc54b9ec8f092"||!cp||cp.exact!==true)
    throw new Error("Exact durable consumed extraction intent required");
  store(key,{...g,status:"RUNNING",invocations:1,body_started:true});
  try {
    const text=load("p196_ten_row_gap_literal_extractor01_text");
    const template=load("p196_ten_row_gap_literal_template01_text");
    const eh=hashUtf8(text),th=hashUtf8(template);
    if(eh.sha256!=="f9232c70429306ec0f8fc1d0ac5ee2c78a91821875f3d2dfcc6bd66c669774bf"||eh.bytes!==20250||
       th.sha256!=="148aacb9c4d887572b2837a952fdb3569797a77e79b09de7357e1d676ace7cbf"||th.bytes!==21249)
      throw new Error("Exact frozen extractor/template required");
    const pinText=load("p196_ten_row_gap_literal_actual_result_binding_text"),ph=hashUtf8(pinText);
    if(!g.actual_result_binding||ph.sha256!==g.actual_result_binding.sha256||
       ph.bytes!==g.actual_result_binding.bytes)
      throw new Error("Exact actual-result binding required");
    const pin=JSON.parse(pinText),qg=load("history159_ten_row_gap_execution01");
    if(!qg||qg.status!=="RETURNED"||qg.invocations!==1||
       qg.program_sha256!=="526e510634c9a8aa75fa93a63bfe3e1b772ea9571d2ec976c4c77440d4ab7f49"||
       qg.result_identity?.sha256!==pin.sha256||qg.result_identity?.bytes!==pin.bytes)
      throw new Error("Original query guard must remain RETURNED1");
    const names=["p196_zero_filter_base_input_text","p196_zero_filter_six_input_text",
      "p196_binary04_actual_result_text","p196_zero_actual_result_text",
      "p196_eighth_actual_result_text","p196_ninth_actual_result_text",
      "p196_tenth_actual_result_text","p196_linked_six_actual_result_text",
      "p196_two_eight_actual_result_text"];
    const raws=names.map(name=>load(name));
    const extract=eval("("+text+")");
    const result=extract(raws,load("p196_ten_row_gap_actual_result_text"),pin,template,hashUtf8);
    store("p196_ten_row_gap_literal_first_result",result);
    const raw=JSON.stringify(result,null,2)+"\n";
    store("p196_ten_row_gap_literal_first_result_text",raw);
    const identity=hashUtf8(raw);
    store("p196_ten_row_gap_literal_first_result_identity",identity);
    store(key,{...g,status:"RETURNED",invocations:1,body_started:true,result:identity});
    return identity;
  } catch(error) {
    const failure={name:String(error?.name||"Error"),message:String(error?.message||error)};
    store("p196_ten_row_gap_literal_first_exception",failure);
    store(key,{...g,status:"THREW",invocations:1,body_started:true,first_exception:failure});
    throw error;
  }
}

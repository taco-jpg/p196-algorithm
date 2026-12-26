
function buildSeventeenPairControls(base,facts,authorities,reviewBlock) {
 const changes=[];
 const edit=(path,text,from,to,count)=>{
  const actual=text.split(from).length-1;if(count!==undefined&&actual!==count)throw Error(path+": "+actual+" != "+count+" for "+from);if(!actual)throw Error(path+": absent "+from);
  const positions=[];for(let q=0;;){const i=text.indexOf(from,q);if(i<0)break;positions.push(i);q=i+from.length;}
  changes.push({path,from,to,count:actual,positions});return text.split(from).join(to);
 };
 const modules=["P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming","P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing"];
 let p=base["prepare_offset_pair.py"],d=base["offset_seven_wrap_two_gate.py"];
 p=edit(facts.preparer,p,"Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage two new full1 sources without proof execution.","Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage repaired full1 and new full3 sources without proof execution.",1);
 p=edit(facts.preparer,p,"research/checkpoints/serotine91-offset-seven-wrap-two-verification-20261224",facts.directory,1);
 p=edit(facts.preparer,p,"research/serotine91-offset-seven-wrap-two-verify-20261224",facts.branch,1);
 p=edit(facts.preparer,p,'MODULES=["P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming","P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming"]',"MODULES="+JSON.stringify(modules)+"\nCOUNTS=[1,3]\nAUDIT_QUERY_ORDERS=[\"examples_then_queries\",\"queries_then_examples\"]",1);
 p=edit(facts.preparer,p,"p196-offset-seven-wrap-two-payload-v1","p196-seventeen-nine-following-two-payload-v1",1);
 p=edit(facts.preparer,p,"p196-r91-offset-seven-wrap-two-input-v1","p196-r91-seventeen-nine-following-two-input-v1",1);
 p=edit(facts.preparer,p,"offset_seven_wrap_two_gate.py",facts.driver,1);
 p=edit(facts.preparer,p,"len(row['endpoints'])==len(row['type_examples'])==1","len(row['endpoints'])==len(row['type_examples'])==COUNTS[index]",1);
 p=edit(facts.preparer,p,"Both targets require the complete full1 audit","Exact full1 and full3 audits required",1);
 p=edit(facts.preparer,p,"            require(audit.decode()==row['audit_header']+'\\n'.join(row['type_examples'])+'\\n'+''.join('#print axioms '+n+'\\n' for n in row['endpoints']),'Expanded audit differs')",
"            require(row['audit_query_order']==AUDIT_QUERY_ORDERS[index],'Exact audit query order differs')\n            queries=''.join('#print axioms '+n+'\\n' for n in row['endpoints'])\n            if row['audit_query_order']=='queries_then_examples':\n                intended_audit=row['audit_header']+queries+'\\n'+'\\n'.join(row['type_examples'])\n            else:\n                intended_audit=row['audit_header']+'\\n'.join(row['type_examples'])+'\\n'+queries\n            require(audit.decode()==intended_audit,'Expanded audit differs')",1);
 p=edit(facts.preparer,p,"p196-r91-offset-seven-wrap-two-control-v1","p196-r91-seventeen-nine-following-two-control-v1",1);
 p=edit(facts.preparer,p,"EXACT_TWO_TARGET_OFFSET_PAIR_PREPARED_NO_NATIVE","EXACT_TWO_TARGET_SEVENTEEN_FOLLOWING_PREPARED_NO_NATIVE",1);

 d=edit(facts.driver,d,"Verify two new full1 offset-seven and E17/A9 modules with three exact accepted imports; no old native.","Verify repaired E17/A9 full1 and new E17/A9 following full3 with three exact accepted imports; no old native.",1);
 d=edit(facts.driver,d,'MODULES = ["P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming","P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming"]',"MODULES = "+JSON.stringify(modules),1);
 d=edit(facts.driver,d,"COUNTS = [1, 1]","COUNTS = [1, 3]\nAUDIT_QUERY_ORDERS = [\"examples_then_queries\", \"queries_then_examples\"]",1);
 d=edit(facts.driver,d,"research/serotine91-offset-seven-wrap-two-verify-20261224",facts.branch,1);
 d=edit(facts.driver,d,'GROUPS = ["five_four_ten_seven_incoming1","five_four_seventeen_nine_incoming1"]','GROUPS = ["five_four_seventeen_nine_incoming1","five_four_seventeen_nine_following3"]',1);
 d=edit(facts.driver,d,'SCOPES = ["New actual offset-seven full1; exact accepted Foundation, RepeatZero and Incoming copied with zero old native.","New actual E17/A9 continuation full1; original Incoming batch context and accepted prefix validated with zero old native."]',
'SCOPES = ["Repaired actual E17/A9 incoming full1; original failed attempt preserved and exact accepted Foundation, RepeatZero and Incoming copied with zero old native.","New E17/A9 following full3 with preventative typed local arithmetic repair; exact actual row and carry premises retained, no old native."]',1);
 d=edit(facts.driver,d,"offset_seven_wrap_two_gate.py",facts.driver,1);
 d=edit(facts.driver,d,"p196-r91-offset-seven-wrap-two-control-v1","p196-r91-seventeen-nine-following-two-control-v1",1);
 d=edit(facts.driver,d,"def expected_audit(row):\n","def expected_audit(row):\n    if row.get(\"audit_query_order\") == \"queries_then_examples\":\n        return row[\"audit_header\"] + \"\".join(\"#print axioms \" + name + \"\\n\" for name in row[\"endpoints\"]) + \"\\n\" + \"\\n\".join(row[\"type_examples\"])\n",1);
 d=edit(facts.driver,d,'    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")',
'    h.require([row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS, "Exact audit query orders required")\n    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")',1);
 d=edit(facts.driver,d,'len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 4, "Exactly four distinct endpoints required"',1);
 d=edit(facts.driver,d,"TWO_MODULES_TWO_ENDPOINTS_PASS","TWO_MODULES_FOUR_ENDPOINTS_PASS",2);
 d=edit(facts.driver,d,"Two new reviewed targets in fixed order, two complete endpoint audits and six new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Incoming retains its genuine original batch context and accepted prefix; every original partial outcome is preserved.",
"Two new reviewed targets in fixed order, four complete endpoint audits and six new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Successful offset-seven is excluded from new execution; the actual original failure and complete accepted import contexts remain preserved.",1);

 p=edit(facts.preparer,p,"AUTHORITIES={\"P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming\":[\"71a454b006f084fc4cac4bca157abcc1d9a8f9fc\",\"c8c721fac8f952a803a142a944f5ecf5897d9212\"],\"P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming\":[\"f41b957a980bb73f0c5fe7d83cc6920f712d55f0\",\"c89c299b5b541b95da99ea2835ac91344eb7d7df\"]}","AUTHORITIES="+JSON.stringify(authorities),1);
 p=edit(facts.preparer,p,"REVIEW_EXPECTATIONS=[[\"PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING\",374],[\"PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING\",215]]",
'DELTA_CHECK_COUNTS=[108,130]\nFULL_REVIEW_EXPECTATIONS=[["PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING",215],["PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING",272]]',1);
 p=edit(facts.preparer,p,"            raw_packet=payload[prefix+'SOURCE_PACKET.json']; raw_review=payload[prefix+'support_source_review.json']\n            require([pin(raw_packet)['git_blob'],pin(raw_review)['git_blob']]==AUTHORITIES[row['module']],'Exact source/review authority differs')\n            packet=json.loads(raw_packet); review=json.loads(raw_review); metadata=json.loads(payload[prefix+'ENDPOINTS.json'])\n            source=payload['sources/'+short+'.lean.txt']; audit=payload[row['audit_path']]\n            require(file_body(packet['files'][short+'.lean.txt']).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')\n            for kind,raw in [('source',source),('audit',audit)]:\n                require(all(review[kind][k]==pin(raw)[k] for k in ('bytes','sha256','git_blob')),'Independent reviewed bytes differ')\n                require(row[kind+'_bytes']==len(raw) and row[kind+'_sha256']==pin(raw)['sha256'],'Current row identity differs')\n            require([review['status'],review['check_count']]==REVIEW_EXPECTATIONS[index],'Exact review scope differs')\n",reviewBlock,1);
 p=edit(facts.preparer,p,"('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json')","('SOURCE_PACKET.json','ENDPOINTS.json','independent_source_delta_review.json','original_full_source_packet.json','original_full_source_review.json')",1);
 const sourceAuthorities=Object.fromEntries(Object.entries(authorities).map(([name,a])=>[name,{packet_blob:a[0],review_blob:a[1],original_packet_blob:a[2],original_full_review_blob:a[3]}]));
 d=edit(facts.driver,d,"SOURCE_AUTHORITIES = {\"P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming\":{\"packet_blob\":\"71a454b006f084fc4cac4bca157abcc1d9a8f9fc\",\"review_blob\":\"c8c721fac8f952a803a142a944f5ecf5897d9212\"},\"P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming\":{\"packet_blob\":\"f41b957a980bb73f0c5fe7d83cc6920f712d55f0\",\"review_blob\":\"c89c299b5b541b95da99ea2835ac91344eb7d7df\"}}","SOURCE_AUTHORITIES = "+JSON.stringify(sourceAuthorities),1);
 return {prepare:p,driver:d,changes,modules,authorities,source_authorities:sourceAuthorities};
}

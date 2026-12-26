function compareBridgeDiagnosticSource(F,C) {
 const producer=F["print_retained_diagnostics.py"],decoder=F["decoder/decode_owned_official_stdout.js"];
 const base={ROOT:C.root,package:"/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix};
 base.PACKAGE=base.package;base.D=base.ROOT+"/"+C.d;base.STATE=base.D+"/hosted_first_official";base.GATE=base.D+"/official_gate";base.ATTEMPT=base.GATE+"/transport_kernel_verification/"+C.group+"/attempt_0001";
 const pRows=[],dRows=[],checks=[];
 for(const line of producer.split("\n")){const m=/^\s+\('([^']+)', (package|STATE|D|GATE|ATTEMPT) \/ '([^']+)', (workspace|ROOT)\),?$/.exec(line);if(m)pRows.push({role:m[1],path:base[m[2]]+"/"+m[3]});}
 for(const line of decoder.split("\n")){const m=/^\s+\['([^']+)',(PACKAGE|STATE|D|GATE|ATTEMPT)\+'([^']+)'\],?$/.exec(line);if(m)dRows.push({role:m[1],path:base[m[2]]+m[3]});}
 const eq=(name,a,b)=>checks.push({name,actual:a,expected:b,pass:JSON.stringify(a)===JSON.stringify(b)});
 eq("producer literal row count",pRows.length,25);eq("decoder literal row count",dRows.length,25);
 const contract=JSON.parse(F["decoder/decoder_contract.json"]).fixed_roles;
 for(let i=0;i<25;i++){eq("producer role/path:"+i,pRows[i],contract[i]);eq("decoder role/path:"+i,dRows[i],contract[i]);}
 eq("unique roles",new Set(contract.map(x=>x.role)).size,25);eq("unique paths",new Set(contract.map(x=>x.path)).size,25);
 for(const s of ["MAX_FILE_BYTES = 4 * 1024 * 1024","MAX_TOTAL_BYTES = 16 * 1024 * 1024","CHUNK_BYTES = 3072"])eq("producer bound:"+s,producer.includes(s),true);
 for(const s of ["const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;","if(code>=0xD800&&code<=0xDFFF)","if(originalLogUtf8Bytes>MAX_ORIGINAL_LOG_UTF8_BYTES)"])eq("whole input guard:"+s,decoder.includes(s),true);
 eq("one future decoder function",decoder.split("function decodeNativeEdgeAdmissionBridgeOwnedOfficialDiagnostics(log)").length-1,1);
 return {schema:"p196-native-edge-admission-bridge-static-diagnostic-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass).length,records:checks,producer_rows:pRows,decoder_rows:dRows,source_evaluations:0,decoder_invocations:0,original_intake_calls:0};
}

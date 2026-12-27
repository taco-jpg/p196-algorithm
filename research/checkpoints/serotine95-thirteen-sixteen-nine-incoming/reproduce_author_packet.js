function reproduceAuthorPacket(files){
 const input=JSON.parse(files["AUTHOR_INPUTS.json"]);
 const digests=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")();
 const pin=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(digests());
 const parse=new Function(files["declarations.js"]+"\nreturn declarations;")();
 const check=new Function(files["check_source_packet.js"]+"\nreturn verifySourcePacket;")();
 const result=check(input,parse,pin);
 const actual=JSON.stringify(result,null,2)+"\n";
 return {result,checks_json_exact:actual===files["AUTHOR_CHECKS.json"],inputs_pin:pin(files["AUTHOR_INPUTS.json"]),checker_pin:pin(files["check_source_packet.js"])};
}

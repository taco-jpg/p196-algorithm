function reproduceMatchedEightCurrentPorts(checkerRaw,inputRaw){
  const {U,reviewMatchedEightCurrentPorts}=new Function(checkerRaw+"\nreturn {U,reviewMatchedEightCurrentPorts};")();
  const pin=(raw,expected)=>{const got=U.pin(raw);for(const key of ["bytes","sha256","git_blob"])if(got[key]!==expected[key])throw Error("Exact identity mismatch: "+key);};
  pin(checkerRaw,{"bytes":51387,"sha256":"ac0e28f3ad3be290ffd7903f052cc73cd5f0e1488701e303d47028f082041abe","git_blob":"020dfd3e16f477fd464f68fbf399e7cfd69ad869"});pin(inputRaw,{"bytes":415665,"sha256":"937de5e3e7f6d5c1e2d82fd36c0ce3f8a83305d3e93219779fe4b81c8920c98f","git_blob":"c13591ab16a95dfcbf9716e6e71ecbb7048755e0"});
  const report=JSON.stringify(reviewMatchedEightCurrentPorts(JSON.parse(inputRaw)),null,2)+"\n";
  pin(report,{"bytes":500673,"sha256":"5def6b2a60f0ba05849b0594c6845e249be9e3091a17e1cbf9b3f70d23650aa0","git_blob":"491af7e07601cee80aa8b2e46e29760043edf615"});return report;
}

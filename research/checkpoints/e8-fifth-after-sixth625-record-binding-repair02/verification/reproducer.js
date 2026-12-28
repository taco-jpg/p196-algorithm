async function reproduceFifthRecordRepair(readText,pin,canon){
 const spec=JSON.parse(await readText({git_blob:"7621988b1d73fbc47aa163489a2f5320a6d601c7",sha256:"08a81ca81fe33840577a9df4fd6467164193e63278782680c166e3ba2fdb6a8d",bytes:8982}));
 const input={};for(const [key,p]of Object.entries(spec.inputs)){const text=await readText(p);if(JSON.stringify(pin(text))!==JSON.stringify(p))throw Error("input identity "+key);input[key]=text;}
 const verifierText=await readText({git_blob:"05c2dbb8cfcdf2b9e2a338065c0f4c42262f5be4",sha256:"f5b0153d3803fd524177b5367636fb95141ce5d35b3e0e8235ffc31d4f24d5ae",bytes:12877});
 const extractorText=await readText(spec.extractor);
 return eval("("+verifierText.trim()+")")(input,spec.inputs,pin,canon,eval("("+extractorText.trim()+")"));
}

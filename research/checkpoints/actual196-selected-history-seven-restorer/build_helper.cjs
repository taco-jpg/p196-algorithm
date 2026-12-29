function buildSevenRestorer(baseline, frames, wrapper) {
 let code=baseline, numericPhase=true;
 for(const f of frames){
  if(f.numeric!==undefined){if(!numericPhase)throw Error("numeric phase order");const re=new RegExp("\\b"+f.numeric+"\\b","g");if((code.match(re)||[]).length!==f.count)throw Error("numeric occurrence mismatch");code=code.replace(re,"__COUNT_"+f.replacement+"__");continue;}
  if(numericPhase){code=code.replace(/__COUNT_(\d+)__/g,"$1");numericPhase=false;}
  if(f.constant){if(code.split(f.old).length!==2)throw Error("constant frame mismatch");code=code.replace(f.old,f.replacement);}
  else{if(code.split(f.old).length-1!==f.count)throw Error("replacement frame mismatch");code=code.split(f.old).join(f.replacement);}
 }
 code=code.replace(/base139/g,"base141").replace(/Base139/g,"Base141").replace(/complete141/g,"complete147").replace(/Complete141/g,"Complete147").replace("Restore two received accepted selected-history providers after the exact139 pipeline.","Restore six received accepted selected-history providers after the exact141 pipeline.");
 code=code.replace('here / "PROVIDER_UNION139.json"','here / "__BASE_UNION141__.json"').replace('here / "PROVIDER_UNION141.json"','here / "PROVIDER_UNION147.json"').replace('here / "__BASE_UNION141__.json"','here / "PROVIDER_UNION141.json"');
 return code+wrapper;
}
module.exports={buildSevenRestorer};

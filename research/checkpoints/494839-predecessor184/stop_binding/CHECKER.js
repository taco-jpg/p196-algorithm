function bindPhase36OneStops(raw, verified, stopsSource, H) {
"use strict";
const started=Date.now(), require=(x,m)=>{if(!x)throw new Error(m);};
require(verified.git_blob==="4b5c8cc321011adc512dae8638ac53f046382493" &&
  verified.bytes===4899528 &&
  verified.sha256==="f852330acce011077afbb73cf13e8ca0bb99df4cf79ad670817d0dca3df3baaf","WHOLE_PRIOR_IDENTITY");
require(raw.length===verified.bytes,"RAW_LENGTH");
const first=stopsSource.indexOf("def oneStops"),last=stopsSource.indexOf("def twoStops");
require(first>=0&&last>first,"STOP_SECTION");
const lines36=stopsSource.slice(first,last).split("\n").filter(x=>/^  \| 36 =>/.test(x));
require(lines36.length===1,"STOP36_DECLARATION");
const literals=[...lines36[0].matchAll(/\[(?:\d+,)*\d+\]/g)].map(x=>JSON.parse(x[0]));
require(literals.length===2&&literals.every(x=>x.length===10),"TWO_LITERAL_STOPS");
const selected=[];let offset=0,lineNumber=0;
while(offset<raw.length){
 const end=raw.indexOf("\n",offset);require(end>=0,"FINAL_NEWLINE");
 const text=raw.slice(offset,end+1);require(text.length<=262144,"LINE_BYTE_BOUND");
 const row=JSON.parse(text);lineNumber++;
 if(row.state?.phase===36&&row.provider?.kind==="ONE_NEGATIVE"){
  require(Array.isArray(row.provider.prefix)&&row.provider.prefix.length===10,"PROVIDER_PREFIX");
  require(literals.some(q=>JSON.stringify(q)===JSON.stringify(row.provider.prefix)),"PUBLISHED_STOP_BINDING");
  selected.push({original_line:lineNumber,start_byte:offset,end_byte:end+1,line_pin:H.pin(text),text,record:row});
 }
 offset=end+1;
 if((lineNumber&255)===0)require(Date.now()-started<=15000,"STATIC_COPY_WALL");
}
require(selected.length>0,"NO_SELECTED_LINES");
const bindings=literals.map(prefix=>({prefix,lines:selected.filter(x=>JSON.stringify(x.record.provider.prefix)===JSON.stringify(prefix)).map(x=>x.original_line)}));
require(bindings.every(x=>x.lines.length>0),"BOTH_PUBLISHED_STOPS_BOUND");
const value={schema:"p196-free65-phase36-original-stop-bindings-v1",
status:"EXACT_ORIGINAL_LINES_BOUND_TO_PUBLISHED_LITERALS",original:verified,
original_line_count:lineNumber,selected_line_count:selected.length,
published_definition_line:lines36[0],bindings,records:selected,
qualification:"Copied retained negative-provider records only. No memo classification is adopted as a formal exclusion; no old4238 result or invocation was accessed.",
actions:{transition_evaluations:0,classifier_calls:0,old4238_attempt_reads:0,old4238_retries:0,Lean:0},elapsed_ms:Date.now()-started};
require(JSON.stringify(value).length<=2097152,"STATIC_RESULT_BOUND");
require(Date.now()-started<=15000,"STATIC_COPY_WALL");
return value;
}

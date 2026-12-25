function decodeSavedFifth(base64) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const text=base64.replace(/\s/g,"");
  if(text.length%4 || /[^A-Za-z0-9+/=]/.test(text)) throw new Error("invalid-base64");
  const bytes=[];
  for(let i=0;i<text.length;i+=4) {
    const a=alphabet.indexOf(text[i]),b=alphabet.indexOf(text[i+1]),c=text[i+2]==="="?0:alphabet.indexOf(text[i+2]),d=text[i+3]==="="?0:alphabet.indexOf(text[i+3]);
    if(a<0||b<0||c<0||d<0)throw new Error("invalid-base64-digit");
    const n=(a<<18)|(b<<12)|(c<<6)|d;bytes.push((n>>>16)&255);
    if(text[i+2]!=="=")bytes.push((n>>>8)&255);if(text[i+3]!=="=")bytes.push(n&255);
  }
  const u32=i=>(bytes[i]|(bytes[i+1]<<8)|(bytes[i+2]<<16)|(bytes[i+3]<<24))>>>0;
  if(String.fromCharCode(...bytes.slice(0,8))!=="P196F5V1"||u32(8)!==3072||u32(12)!==14||bytes.length!==43024)throw new Error("saved-format-mismatch");
  const records=[];let previous=-1;
  for(let i=0;i<3072;i++) {
    const at=16+14*i,id=u32(at),path=Math.floor(id/(19*512)),initial=Math.floor(id/512)%19,cutCode=id%512,ys=bytes.slice(at+4,at+14);
    if(id<=previous||path>=268||ys[0]!==initial||ys.some(x=>x>18))throw new Error("saved-record-binding");
    records.push({index:i,encoded_fifth_id:id,saved_path_index:path,initial_fifth:initial,fifth_cut_code:cutCode,fifths:ys});previous=id;
  }
  return {bytes,records};
}

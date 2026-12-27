function applyCompactDeltaStreaming(bits,record){
 if(record.encoding!=="unsigned-varint-rle-differences-hex"||record.ambientBytes!==bits.length)throw Error("delta framing");
 let at=0,vertex=0,changes=0,added=0,removed=0;
 function read(){let n=0,factor=1;for(;;){if(at+2>record.data.length)throw Error("truncated varint");const b=parseInt(record.data.slice(at,at+2),16);at+=2;n+=(b&127)*factor;if(b<128)return n;factor*=128;}}
 while(at<record.data.length){const gap=read(),count=read();for(let j=0;j<count;j++){vertex+=gap;if(vertex<0||vertex>=8*bits.length)throw Error("delta vertex");const mask=1<<(vertex&7),i=vertex>>3;if(bits[i]&mask)removed++;else added++;bits[i]^=mask;changes++;}}
 if(changes!==record.changes||record.added!==undefined&&added!==record.added||record.removed!==undefined&&removed!==record.removed)throw Error("delta totals");return{changes,added,removed};
}
function countByteBits(bits){const pop=new Uint8Array(256);for(let i=1;i<256;i++)pop[i]=pop[i>>1]+(i&1);let n=0;for(const b of bits)n+=pop[b];return n;}

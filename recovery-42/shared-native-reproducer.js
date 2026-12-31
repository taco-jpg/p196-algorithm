return function(H,T,SOURCEraw,checkerRaw){
const expected={"source":{"bytes":773003,"sha256":"33d907b055cc620ca5cce42d5287c530512af751d8259de5045d81284dfc9634","git_blob":"4c759745f1aa8211e719e317011fbf8e6964b043"},"checker":{"bytes":26977,"sha256":"72640c4f0e62b66adc02fb3f7383c6f40890ec576b3dc46cb86adb80ff3518af","git_blob":"7bfda0870b4068ac619d8ce99d143ced40fca847"},"result":{"bytes":142126,"sha256":"7f185eaffe9b497b3ad3d6b2c7fe8e5277de3f8ab84ca75a2e77e588ef6ff749","git_blob":"2f2fe5bca58cab849c0467194cde3c1904c0b609"}};
function same(a,b){return ['bytes','sha256','git_blob'].every(k=>a[k]===b[k]);}
if(!same(H.pin(SOURCEraw),expected.source)||!same(H.pin(checkerRaw),expected.checker))throw Error('EXACT_CURRENT_SOURCE_AND_CHECKER');
const result=new Function(checkerRaw)()(H,T,SOURCEraw),raw=JSON.stringify(result,null,2)+'\n';
if(!same(H.pin(raw),expected.result))throw Error('EXACT_COMPLETE_RESULT');
return {result,complete_utf8:raw,identity:H.pin(raw)};
};

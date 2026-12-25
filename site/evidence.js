"use strict";
// A small deterministic ZIP writer for the fixed set of data files
// below. Entries use method 0 (stored). The browser never opens an archive.
const ClockwingEvidence=(()=>{
  const encoder=new TextEncoder();
  const crcTable=Uint32Array.from({length:256},(_,c)=>{
    for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);
    return c;
  });
  function fileCrc(data){
    let c=0xffffffff;
    for(const byte of data)c=crcTable[(c^byte)&255]^(c>>>8);
    return (c^0xffffffff)>>>0;
  }
  function zip(files){
    const local=[],central=[];
    let offset=0, size=0;
    for(const [name,content] of files){
      const label=encoder.encode(name);
      const data=typeof content==="string"?encoder.encode(content):content;
      const head=new Uint8Array(30+label.length);
      const h=new DataView(head.buffer);
      h.setUint32(0,0x04034b50,true);
      h.setUint16(4,20,true);
      h.setUint16(12,33,true); // 1980-01-01. No workstation metadata.
      h.setUint32(14,fileCrc(data),true);
      h.setUint32(18,data.length,true);
      h.setUint32(22,data.length,true);
      h.setUint16(26,label.length,true);
      head.set(label,30);
      const index=new Uint8Array(46+label.length);
      const d=new DataView(index.buffer);
      d.setUint32(0,0x02014b50,true);
      d.setUint16(4,20,true);
      index.set(head.subarray(4,30),6);
      d.setUint32(42,offset,true);
      index.set(label,46);
      local.push(head,data);
      central.push(index);
      offset+=head.length+data.length;
      size+=index.length;
    }
    const archive=new Uint8Array(offset+size+22);
    let at=0;
    for(const part of [...local,...central]){
      archive.set(part,at);
      at+=part.length;
    }
    const end=new DataView(archive.buffer,at);
    end.setUint32(0,0x06054b50,true);
    end.setUint16(8,files.length,true);end.setUint16(10,files.length,true);
    end.setUint32(12,size,true);end.setUint32(16,offset,true);
    return archive;
  }
  function bundle(evaluate,source,profile){
    const get=mode=>{
      const result=evaluate(mode,source,profile);
      if(!result.ok)throw Error(result.text);
      return result.text;
    };
    const hex=get(9);
    if(!/^(?:[\da-f]{2})+$/i.test(hex))throw Error("Invalid WebAssembly encoding");
    const direct=Uint8Array.from(hex.match(/../g),b=>parseInt(b,16));
    if(!WebAssembly.validate(direct))throw Error("Invalid WebAssembly file");
    return zip([
      ["program.cw",source],["target.host",profile],["direct.wasm",direct],
      ["Expansion.lean",get(24)],["Origin.lean",get(25)],["listing.txt",get(4)],["bounds.txt",get(0)],
      ["README.txt",[
        "Clockwing 0.8.10    Verification inputs",
        "",
        "Research preview. Use simulated I/O only. Keep off live machinery.",
        "Review code before executing it. You run it at your own risk.",
        "To the extent permitted by law, the authors and contributors provide",
        "Clockwing without warranty and accept no liability for loss or damage",
        "arising from its use. Mandatory rights and liabilities remain unaffected.",
        "https://ox24.github.io/clockwing/#caution",
        "",
        "These files were generated from the same editor contents. Generation alone",
        "does not establish any proof. Preserve all bytes including whitespace.",
        "",
        "From this directory with Clockwing 0.8.10, Lean 4.19.0 and Z3 4.15.3 on PATH",
        "",
        "clockwing prove program.cw",
        "clockwing expand program.cw target.host --check Expansion.lean",
        "clockwing attest program.cw target.host direct.wasm --check Origin.lean",
        "",
        "The first command is finite exploration. Its transition limit can be",
        "exceeded even when symbolic verification succeeds. The last two",
        "regenerate and compare the scripts before checking them.",
        "",
        "Independent check with the fixed proof in a trusted 0.8.10 source kit",
        "",
        "python /path/to/clockwing/tools/review.py program.cw target.host direct.wasm",
        "",
        "This check needs Python, Lake and Lean. Supply --example OFFSET,VALUE,...",
        "if the default initial input fails an entry condition. See docs/verification.md.",
        "A proof depends on the specified model and target bounds. No hardware",
        "execution time has been established by downloading these files.",""
      ].join("\n")]
    ]);
  }
  return {bundle,zip};
})();
if(typeof module!=="undefined")module.exports=ClockwingEvidence;

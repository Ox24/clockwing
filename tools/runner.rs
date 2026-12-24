//! Host for the standalone Rust target. Binary I/O stays outside the kernel.
use generated::{kernel::{Machine,Stamp},TASK};
use std::io::{self, Read, Write};
fn main(){
    if std::env::args().nth(1).as_deref()==Some("--words"){
        println!("{:?}",generated::WORDS);
        return;
    }
    let mut data=Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    assert_eq!(data.len()%152,0);
    let mut stdout=io::BufWriter::new(io::stdout().lock());
    let mut vm=Machine::new(&TASK);
    for row in data.chunks_exact(152){
        let get=|i:usize|u32::from_le_bytes(row[4*i..4*i+4].try_into().unwrap());
        let meta=Stamp{expected:get(0),sequence:get(1),invalid:get(2)!=1,age:get(3),start:get(4)};
        let got=vm.prepare(&TASK,row[24..].try_into().unwrap(),meta).finish(get(5));
        stdout.write_all(&[got.fault as u8]).unwrap();
        stdout.write_all(got.output).unwrap();
    }
}

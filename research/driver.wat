;; Batch test harness for a separately instantiated controller. All host
;; loops and the 43-page buffer here belong to the test process. They are
;; absent from the controller. 10,000 rows fit in 2,810,000 bytes.
(module
  (import "task" "put" (func $put (param i32 i32) (result i32)))
  (import "task" "get" (func $get (param i32) (result i32)))
  (import "task" "begin" (func $begin (param i32 i32 i32 i32 i32) (result i32)))
  (import "task" "finish" (func $finish (param i32) (result i32)))
  (memory (export "buffer") 43 43)
  (func (export "replay")
    (local $in i32) (local $out i32) (local $i i32) (local $n i32)
    (local.set $out (i32.const 1520000))
    (loop $rows
      (local.set $i (i32.const 0))
      (loop $input
        (if (call $put (local.get $i)
              (i32.load8_u offset=24 (i32.add (local.get $in) (local.get $i))))
          (then unreachable))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br_if $input (i32.lt_u (local.get $i) (i32.const 128))))
      (if (call $begin (i32.load (local.get $in)) (i32.load offset=4 (local.get $in))
            (i32.load offset=8 (local.get $in)) (i32.load offset=12 (local.get $in))
            (i32.load offset=16 (local.get $in)))
        (then unreachable))
      (local.set $n (call $finish (i32.load offset=20 (local.get $in))))
      (if (i32.gt_u (local.get $n) (i32.const 10)) (then unreachable))
      (i32.store8 (local.get $out) (local.get $n))
      (local.set $i (i32.const 0))
      (loop $output
        (local.set $n (call $get (local.get $i)))
        (if (i32.gt_u (local.get $n) (i32.const 255)) (then unreachable))
        (i32.store8 offset=1 (i32.add (local.get $out) (local.get $i)) (local.get $n))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br_if $output (i32.lt_u (local.get $i) (i32.const 128))))
      (local.set $in (i32.add (local.get $in) (i32.const 152)))
      (local.set $out (i32.add (local.get $out) (i32.const 129)))
      (br_if $rows (i32.lt_u (local.get $in) (i32.const 1520000))))))

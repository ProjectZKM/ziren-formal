use super::*;

// Both one-output helpers insert zero into the same second-output slot.
fn builder(root: &Path) {
    let pcs = read(root, "pcs/src/air/builder.rs");
    for direction in ["send", "receive"] {
        let single = method(&pcs, &format!("{direction}_byte"));
        let pair = method(&pcs, &format!("{direction}_byte_pair"));
        let (a, b) = if direction == "send" {
            (
                p!({
                    self.send_byte_pair(opcode, a, Self::Expr::ZERO, b, c, multiplicity);
                }),
                "send",
            )
        } else {
            (
                p!({
                    self.receive_byte_pair(opcode, a, Self::Expr::ZERO, b, c, multiplicity);
                }),
                "receive",
            )
        };
        assert_eq!(single, a);
        let [Stmt::Expr(Expr::MethodCall(m), _)] = pair.stmts.as_slice() else {
            panic!()
        };
        assert_eq!(m.method, b);
        assert_eq!(*m.receiver, p!(self));
        assert_eq!(m.args.len(), 2);
        assert_eq!(m.args[1], p!(LookupScope::Local));
        let Expr::Call(lookup) = &m.args[0] else {
            panic!()
        };
        assert_eq!(*lookup.func, p!(AirLookup::new));
        assert_eq!(lookup.args.len(), 3);
        assert_eq!(lookup.args[1], p!(multiplicity.into()));
        assert_eq!(lookup.args[2], p!(LookupKind::Byte));
        let tuple: Vec<Expr> = vec![
            p!(opcode.into()),
            p!(a1.into()),
            p!(a2.into()),
            p!(b.into()),
            p!(c.into()),
        ];
        assert_eq!(vector(&lookup.args[0]), tuple);
    }
}

fn range(machine: &Path, tags: &Map) {
    let file = read(machine, "range/mod.rs");
    let max = num(constant(&file, "MAX_RANGE_BITS"));
    assert_eq!(
        *constant(&file, "NUM_RANGE_ROWS"),
        p!(1 << (MAX_RANGE_BITS + 1))
    );
    let prep = method(&file, "preprocessed_trace");
    assert_eq!(
        *binding(&prep, "values"),
        p!(zeroed_f_vec::<F>(
            NUM_RANGE_PREPROCESSED_COLS * NUM_RANGE_ROWS
        ))
    );
    let bits = loops(&prep);
    let a = loops(&bits.body);
    assert_eq!(*bits.pat, p!(bits));
    assert_eq!(*bits.expr, p!(0..=MAX_RANGE_BITS));
    assert_eq!(*a.pat, p!(a));
    assert_eq!(*a.expr, p!(0..(1usize << bits)));
    let [_, Stmt::Local(cols), Stmt::Expr(v, _), Stmt::Expr(b, _)] = a.body.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *cols.init.as_ref().unwrap().expr,
        p!(
            values[row * NUM_RANGE_PREPROCESSED_COLS..(row + 1) * NUM_RANGE_PREPROCESSED_COLS]
                .borrow_mut()
        )
    );
    assert_eq!(*v, p!(cols.a = F::from_usize(a)));
    assert_eq!(*b, p!(cols.bits = F::from_usize(bits)));
    let index = expr(
        binding(&a.body, "row"),
        &Map::from([("a".into(), "a".into()), ("bits".into(), "bits".into())]),
    );
    let mult = method(&file, "generate_trace");
    let l = loops(&mult);
    assert_eq!(*l.expr, p!(input.byte_lookups.iter()));
    assert_eq!(*l.pat, p!((lookup, mult)));
    let [.., Stmt::Local(cols), _] = l.body.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *cols.init.as_ref().unwrap().expr,
        p!(trace.row_mut(row).borrow_mut())
    );
    assert_eq!(
        l.body.stmts[0],
        p!(if lookup.opcode != ByteOpcode::Range {
            continue;
        })
    );
    assert_eq!(
        *binding(&l.body, "row"),
        p!((1usize << lookup.b) + lookup.a1 as usize)
    );
    assert_eq!(
        *last(&l.body),
        p!(cols.multiplicity += F::from_usize(*mult))
    );
    let air = method(&file, "eval");
    assert_eq!(
        *binding(&air, "field_op"),
        p!(ByteOpcode::Range.as_field::<AB::F>())
    );
    let Expr::MethodCall(m) = last(&air) else {
        panic!()
    };
    assert_eq!(m.method, "receive_byte");
    assert_eq!(m.args.len(), 5);
    assert_eq!(m.args[0], p!(field_op));
    assert_eq!(m.args[4], p!(local_mult.multiplicity));
    let field = |e: &Expr| {
        if *e == p!(local.a) {
            "a"
        } else if *e == p!(local.bits) {
            "bits"
        } else {
            assert_eq!(*e, p!(AB::Expr::ZERO));
            "0"
        }
    };
    println!("\ndef maxBits : Nat := {max}\ndef rangeHeight : Nat := 1 <<< (maxBits + 1)");
    println!("def slot (a bits : Nat) : Nat := {index}");
    println!(
        "def rangeRow (a bits : Nat) : Message := ⟨{}, {}, 0, {}, {}⟩",
        tags["Range"],
        field(&m.args[1]),
        field(&m.args[2]),
        field(&m.args[3])
    );
}

fn sends(call: &Expr, tags: &Map, values: &[(Expr, &str)], gate: Expr) -> String {
    let Expr::MethodCall(m) = call else { panic!() };
    assert_eq!(*m.receiver, p!(self));
    assert_eq!(m.method, "send_byte");
    assert_eq!(m.args.len(), 5);
    assert_eq!(m.args[4], gate);
    let Expr::Call(f) = &m.args[0] else { panic!() };
    assert_eq!(*f.func, p!(Self::Expr::from_u8));
    let Expr::Cast(c) = &f.args[0] else { panic!() };
    assert_eq!(*c.ty, p!(u8));
    let field = |e: &Expr| {
        if *e == p!(Self::Expr::ZERO) {
            "0"
        } else {
            values.iter().find(|(v, _)| e == v).unwrap().1
        }
    };
    format!(
        "⟨{}, {}, 0, {}, {}⟩",
        tags[&name(&c.expr)],
        field(&m.args[1]),
        field(&m.args[2]),
        field(&m.args[3])
    )
}

fn reg_tuple(e: &Expr) -> String {
    let Expr::MethodCall(m) = e else { panic!() };
    assert_eq!(m.method, "collect");
    let mut x = &*m.receiver;
    let mut fields = vec![];
    while let Expr::MethodCall(chain) = x {
        assert_eq!(chain.method, "chain");
        fields.push(&chain.args[0]);
        x = &chain.receiver;
    }
    fields.push(x);
    fields.reverse();
    let mut components = vec![];
    for e in fields {
        let s = [
            (p!(once(shard.clone())), "[r.shard]"),
            (p!(once(shard)), "[r.shard]"),
            (p!(once(prev_clk)), "[r.previous]"),
            (p!(once(clk)), "[r.clock]"),
            (p!(once(addr.clone())), "[r.address]"),
            (p!(once(addr)), "[r.address]"),
            (
                p!(register_access.prev_value().clone().map(Into::into)),
                "r.prior.toList",
            ),
            (
                p!(register_access.value().clone().map(Into::into)),
                "r.value.toList",
            ),
        ]
        .into_iter()
        .find(|(v, _): &(Expr, &str)| v == e)
        .unwrap()
        .1;
        components.push(s);
    }
    components.join(" ++ ")
}

fn registers(machine: &Path, tags: &Map) {
    let memory = read(machine, "air/memory.rs");
    let bits = num(constant(&memory, "TIMESTAMP_BITS"));
    assert_eq!(
        *constant(&memory, "TIMESTAMP_HIGH_LIMB_BITS"),
        p!((TIMESTAMP_BITS - 16) as u8)
    );
    let time = method(&memory, "send_timestamp_range_checks");
    let [Stmt::Expr(lo, _), Stmt::Expr(hi, _)] = time.stmts.as_slice() else {
        panic!()
    };
    let args = [
        (p!(limb_16), "lo"),
        (p!(limb_high), "hi"),
        (
            p!(Self::Expr::from_u8(TIMESTAMP_HIGH_LIMB_BITS)),
            "(timestampBits - 16)",
        ),
    ];
    println!("\ndef timestampBits : Nat := {bits}");
    println!(
        "def clockMessages (lo hi : Nat) : List Message :=\n  [{}, {}]",
        sends(lo, tags, &args, p!(do_check.clone())),
        sends(hi, tags, &args, p!(do_check))
    );
    let reg = method(&memory, "eval_register_access");
    assert_eq!(
        *binding(&reg, "diff_minus_one"),
        p!(clk.clone() - prev_clk.clone() - Self::Expr::ONE)
    );
    let [.., Stmt::Expr(delay, _), Stmt::Local(_), Stmt::Local(_), Stmt::Local(_), Stmt::Expr(send, _), Stmt::Expr(recv, _)] =
        reg.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(
        *send,
        p!(self.send(
            AirLookup::new(prev_values, do_check.clone(), LookupKind::Memory),
            LookupScope::Local,
        ))
    );
    assert_eq!(
        *recv,
        p!(self.receive(
            AirLookup::new(current_values, do_check, LookupKind::Memory),
            LookupScope::Local,
        ))
    );
    println!(
        "def delayMessage (delta : Nat) : Message := {}",
        sends(
            delay,
            tags,
            &[(p!(diff_minus_one), "delta")],
            p!(do_check.clone())
        )
    );
    for (function, source) in [("regSend", "prev_values"), ("regReceive", "current_values")] {
        println!(
            "def {function} (r : Register) : List Nat :=\n  {}",
            reg_tuple(binding(&reg, source))
        );
    }
}

// Specialize the pair loop to the four destination limbs of an R-type frame.
fn word(machine: &Path, tags: &Map) {
    let helpers = read(machine, "air/word.rs");
    let method = method(&helpers, "slice_range_check_u8");
    let [Stmt::Local(index), Stmt::Expr(Expr::While(pairs), _), Stmt::Expr(Expr::If(tail), _)] =
        method.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*index.init.as_ref().unwrap().expr, p!(0));
    assert_eq!(*pairs.cond, p!(index + 1 < input.len()));
    assert_eq!(*tail.cond, p!(index < input.len()));
    assert!(tail.else_branch.is_none());
    let [Stmt::Expr(call, _), Stmt::Expr(inc, _)] = pairs.body.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(*inc, p!(index += 2));
    let mut messages = Vec::new();
    for i in (0..4).step_by(2) {
        let lo = format!("(w.get {})", i);
        let hi = format!("(w.get {})", i + 1);
        let args = [
            (p!(input[index].clone()), lo.as_str()),
            (p!(input[index + 1].clone()), hi.as_str()),
        ];
        messages.push(sends(call, tags, &args, p!(mult.clone())));
    }
    println!(
        "\ndef wordMessages (w : Vector Nat 4) : List Message :=\n  [{}]",
        messages.join(", ")
    );
}

fn bitwise(machine: &Path, tags: &Map) {
    let frame = read(machine, "frame/mod.rs");
    let r = method(&frame, "eval_r_type_frame");
    let positions: Vec<Expr> = r
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Expr(e @ Expr::MethodCall(m), _) if m.method == "eval_register_access" => {
                Some(e.clone())
            }
            _ => None,
        })
        .collect();
    let expected: Vec<Expr> = vec![
        p!(builder.eval_register_access(
            frame.shard,
            clk.clone() + AB::F::from_u32(MemoryAccessPosition::B as u32),
            frame.op_b,
            &frame.op_b_access,
            is_real.clone(),
        )),
        p!(builder.eval_register_access(
            frame.shard,
            clk.clone() + AB::F::from_u32(MemoryAccessPosition::C as u32),
            frame.op_c,
            &frame.op_c_access,
            is_real.clone(),
        )),
        p!(builder.eval_register_access(
            frame.shard,
            clk.clone() + AB::F::from_u32(MemoryAccessPosition::A as u32),
            frame.op_a,
            &frame.op_a_access,
            is_real.clone(),
        )),
    ];
    assert_eq!(positions, expected);
    let stamp: Stmt = p!(builder.send_timestamp_range_checks(frame.clk_16bit_limb,frame.clk_high_limb,is_real.clone()););
    let zero: Stmt = p!(builder.when(frame.op_a_0).assert_word_zero(*frame.op_a_access.value()););
    let dest: Stmt =
        p!(builder.slice_range_check_u8(&frame.op_a_access.access.value.0, is_real.clone()););
    assert!(r.stmts.contains(&stamp) && r.stmts.contains(&zero) && r.stmts.contains(&dest));
    word(machine, tags);
    let clock = method(&frame, "clk_from_r_type_frame");
    assert_eq!(
        *last(&clock),
        p!(AB::Expr::from_u32(1u32 << 16) * frame.clk_high_limb + frame.clk_16bit_limb)
    );
    let chip = method(&read(machine, "alu/bitwise/mod.rs"), "eval");
    assert_eq!(
        *binding(&chip, "is_real"),
        p!(local.is_xor + local.is_or + local.is_and + local.is_nor)
    );
    let gate: Stmt = p!(builder.assert_eq(local.lookup_gate, is_real.clone() * (AB::Expr::ONE - local.frame.op_a_0)););
    assert!(chip.stmts.contains(&gate));
    assert_eq!(*binding(&chip, "av"), p!(*local.frame.op_a_access.value()));
    let Expr::Call(call) = last(&chip) else {
        panic!()
    };
    assert_eq!(*call.func, p!(eval_r_type_frame));
    assert_eq!(call.args[1], p!(&local.frame));
    let l = loops(&chip);
    assert_eq!(
        *l.expr,
        p!(av
            .into_iter()
            .zip(local.frame.op_b_val())
            .zip(local.frame.op_c_val()))
    );
    assert_eq!(*l.pat, p!(((a, b), c)));
    assert_eq!(
        *last(&l.body),
        p!(builder.send_byte(opcode.clone(), a, b, c, local.lookup_gate))
    );
    // Enumerate the leaves of the weighted opcode sum. Rows use a one-hot selector.
    fn leaves(e: &Expr, out: &mut Vec<(String, String)>, tags: &Map) {
        let Expr::Binary(b) = e else { panic!() };
        if matches!(b.op, syn::BinOp::Add(_)) {
            leaves(&b.left, out, tags);
            leaves(&b.right, out, tags);
            return;
        }
        assert!(matches!(b.op, syn::BinOp::Mul(_)));
        let Expr::Field(f) = &*b.left else { panic!() };
        let syn::Member::Named(id) = &f.member else {
            panic!()
        };
        let Expr::MethodCall(m) = &*b.right else {
            panic!()
        };
        assert_eq!(*f.base, p!(local));
        assert_eq!(m.method, "as_field");
        out.push((id.to_string(), tags[&name(&m.receiver)].clone()));
    }
    let mut sels = vec![];
    leaves(binding(&chip, "opcode"), &mut sels, tags);
    println!(
        "\ninductive Selector where\n  | {}\n",
        sels.iter()
            .map(|p| p.0.as_str())
            .collect::<Vec<_>>()
            .join(" | ")
    );
    println!("def bitwise (a b c : Nat) : Selector → Message");
    for (op, code) in sels {
        println!("  | .{op} => ⟨{code}, a, 0, b, c⟩");
    }
}

pub fn extract(root: &Path, machine: &Path, tags: &Map) {
    builder(root);
    range(machine, tags);
    registers(machine, tags);
    bitwise(machine, tags);
}

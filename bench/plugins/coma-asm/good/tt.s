#@ use mach.asm.X86


.text

.global f

f:
#@ assume i32_max > rdi >= 0
        xor     %rax, %rax
        xor     %rbx, %rbx
        xor     %rcx, %rcx
#@ assert rax = rbx = rcx = 0
        mov     %rdi, %r8
.loop:
#@ invariant rax = rbx + rcx
#@ invariant rax <= rdi
#@ invariant rax + r8 = rdi
#@ invariant i32_max > r8 >= 0
        test    %r8, %r8
        jle     .out
.nonz:
        add     $1, %rax
#@ assert r8 > 0
        mov     %r8, %r10
        and     $1,   %r10
        je      .pair
.impair:
        add     $1, %rcx
        sub     $1, %r8
        jmp     .loop
.pair:
        add     $1, %rbx
        sub     $1, %r8
        jmp     .loop
.out:
#@ assert rax = rbx + rcx = rdi
        ret
